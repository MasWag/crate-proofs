use std::io::{self, Read};
use std::ptr::NonNull;

use adler32_reader_creusot::adler32 as adapted;
use adler32_release::adler32 as release;

const BUFFER_LEN: usize = 5552;

enum Event {
    Data { bytes: Vec<u8>, fill: Option<u8> },
    Error(io::ErrorKind),
}

#[derive(Debug)]
struct Payload {
    call: usize,
}

impl std::fmt::Display for Payload {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "scripted error on call {}", self.call)
    }
}

impl std::error::Error for Payload {}

#[derive(Debug, PartialEq, Eq)]
struct Call {
    before: Vec<u8>,
    after: Vec<u8>,
    result: Result<usize, io::ErrorKind>,
}

#[derive(Default)]
struct Trace {
    calls: Vec<Call>,
    buffer: Option<*const u8>,
    error: Option<NonNull<Payload>>,
}

struct ScriptedReader<'a> {
    events: &'a [Event],
    trace: &'a mut Trace,
}

impl Read for ScriptedReader<'_> {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        assert_eq!(buffer.len(), BUFFER_LEN);
        let first_buffer = self.trace.buffer.get_or_insert(buffer.as_ptr());
        assert_eq!(buffer.as_ptr(), *first_buffer);

        let call = self.trace.calls.len();
        let before = buffer.to_vec();
        let result = match &self.events[call] {
            Event::Data { bytes, fill } => {
                if let Some(fill) = fill {
                    buffer.fill(*fill);
                }
                buffer[..bytes.len()].copy_from_slice(bytes);
                Ok(bytes.len())
            }
            Event::Error(kind) => {
                buffer.fill(0xc3);
                let mut payload = Box::new(Payload { call });
                self.trace.error = Some(NonNull::from(payload.as_mut()));
                let payload: Box<dyn std::error::Error + Send + Sync> = payload;
                Err(io::Error::new(*kind, payload))
            }
        };
        self.trace.calls.push(Call {
            before,
            after: buffer.to_vec(),
            result: result.as_ref().copied().map_err(io::Error::kind),
        });
        result
    }
}

fn scalar_checksum(bytes: impl Iterator<Item = u8>) -> u32 {
    let (mut a, mut b) = (1, 0);
    for byte in bytes {
        a = (a + u32::from(byte)) % 65521;
        b = (b + a) % 65521;
    }
    b * 65536 + a
}

fn check(events: &[Event], terminal: usize) {
    let mut adapted_trace = Trace::default();
    let adapted_result = adapted(ScriptedReader {
        events,
        trace: &mut adapted_trace,
    });
    let mut release_trace = Trace::default();
    let release_result = release(ScriptedReader {
        events,
        trace: &mut release_trace,
    });
    for (result, trace) in [
        (adapted_result, &adapted_trace),
        (release_result, &release_trace),
    ] {
        assert_eq!(trace.calls.len(), terminal + 1);
        assert_eq!(trace.calls[0].before, [0; BUFFER_LEN]);
        match &events[terminal] {
            Event::Data { bytes, .. } => {
                assert!(bytes.is_empty());
                let bytes = events[..terminal].iter().flat_map(|event| match event {
                    Event::Data { bytes, .. } => bytes.iter().copied(),
                    Event::Error(_) => panic!("error before terminal event"),
                });
                assert_eq!(result.unwrap(), scalar_checksum(bytes));
            }
            Event::Error(kind) => {
                let error = result.unwrap_err();
                assert_eq!(error.kind(), *kind);
                let payload = error.get_ref().unwrap().downcast_ref::<Payload>().unwrap();
                assert_eq!(payload.call, terminal);
                assert_eq!(Some(NonNull::from(payload)), trace.error);
            }
        }
    }
    assert_eq!(adapted_trace.calls, release_trace.calls);
}

fn data(bytes: Vec<u8>, fill: Option<u8>) -> Event {
    Event::Data { bytes, fill }
}

fn generated_bytes(len: usize, offset: usize) -> Vec<u8> {
    (offset..offset + len)
        .map(|index| ((index * 251) ^ (index >> 7)) as u8)
        .collect()
}

#[test]
fn empty_read_stops_before_later_data() {
    check(&[data(vec![], Some(0xb5)), data(vec![42], None)], 0);
}

#[test]
fn exact_fragment_bounds_with_mutated_and_stale_suffixes() {
    let lengths = [5552, 1, 15, 16, 5551, 5552, 16, 15, 1];
    let mut offset = 0;
    let mut events: Vec<_> = lengths
        .into_iter()
        .enumerate()
        .map(|(index, len)| {
            let bytes = generated_bytes(len, offset);
            offset += len;
            let fill = (index % 2 == 0).then_some(0xa7);
            data(bytes, fill)
        })
        .collect();
    let terminal = events.len();
    events.push(data(vec![], Some(0xff)));
    events.push(data(vec![42], None));
    check(&events, terminal);
}

#[test]
fn large_streams() {
    let mut events = vec![data(vec![0xff; BUFFER_LEN], None)];
    for chunk in 1..64 {
        events.push(data(generated_bytes(BUFFER_LEN, chunk * BUFFER_LEN), None));
    }
    events.push(data(generated_bytes(1200, 64 * BUFFER_LEN), Some(0x5a)));
    let terminal = events.len();
    events.push(data(vec![], None));
    check(&events, terminal);
}

#[test]
fn first_and_late_errors_keep_the_original_payload_and_stop() {
    for kind in [io::ErrorKind::Other, io::ErrorKind::Interrupted] {
        check(&[Event::Error(kind), data(vec![42], None)], 0);
        check(
            &[
                data(vec![0xff; BUFFER_LEN], None),
                data(vec![0x99; 15], Some(0x3c)),
                Event::Error(kind),
                data(vec![42], None),
            ],
            2,
        );
    }
}

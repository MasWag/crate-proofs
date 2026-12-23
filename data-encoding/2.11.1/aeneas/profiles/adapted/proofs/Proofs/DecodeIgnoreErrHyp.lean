/-
  Adapted profile: the arbitrary-input property of the padded decoder `decode_pad_mut_a`
  (pad = true) used by the ignored-character path on arbitrary input. It is a property of
  `decode_pad_mut_a` alone: on a model-accepted input it returns `Ok` with the model's output;
  otherwise it returns `Err` whose `read` is the start of the model's first failing block, with
  the decoded prefix written, the position inside that block, and the weak C-DEC-ERR-POS class
  conditions at that position (the strong kind/position form is false, see DE-002).
-/
import Proofs.DecodeIgnoreApi
import Proofs.DecodeErr
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

def die_PadArb (P : Params) : Prop :=
  ∀ (bit : Std.Usize) (vt : Std.Array Std.U8 256#usize), bit.val = P.bit →
  (∀ c < 256, (vt.val[c]!).val = classByte (P.classify c)) →
  ∀ (input output : Slice Std.U8), input.length % decLen P.bit = 0 →
    output.length = input.length / decLen P.bit * encLen P.bit → input.length ≤ Usize.max / 8 →
    adapted.decode_pad_mut_a bit P.msb P.ctbEff vt true input output ⦃ res =>
      (∀ x, DataEncodingSpec.decode P.bit P.msb P.symbols P.pad P.ctbEff (vals input) = .ok x →
         ∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length ∧
           (vals res.2).take x.length = x) ∧
      (∀ k q, DataEncodingSpec.decode P.bit P.msb P.symbols P.pad P.ctbEff (vals input) = .err k q →
         ∃ part : DecodePartial, res.1 = core.result.Result.Err part ∧
           part.read.val % decLen P.bit = 0 ∧
           part.read.val ≤ part.error.position.val ∧
           part.error.position.val < part.read.val + decLen P.bit ∧
           part.error.position.val < input.length ∧
           (∃ y, DataEncodingSpec.decode P.bit P.msb P.symbols P.pad P.ctbEff
               ((vals input).take part.read.val) = .ok y ∧
             part.written.val = y.length ∧ (vals res.2).take y.length = y) ∧
           (∃ k' q', DataEncodingSpec.decode P.bit P.msb P.symbols P.pad P.ctbEff
               (((vals input).drop part.read.val).take (decLen P.bit)) = .err k' q') ∧
           part.error.kind ≠ DecodeKind.Length ∧
           (part.error.kind = .Symbol →
             ∀ v, P.classify ((vals input).getD part.error.position.val 0) ≠ .symbol v) ∧
           (part.error.kind = .Trailing →
             (∃ v, P.classify ((vals input).getD part.error.position.val 0) = .symbol v) ∧
               P.ctbEff = true) ∧
           (part.error.kind = .Padding →
             P.classify ((vals input).getD part.error.position.val 0) = .padding)) ⦄

end DataEncodingProofs

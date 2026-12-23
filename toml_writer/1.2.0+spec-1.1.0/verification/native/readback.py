"""Check TOML 1.0-compatible standalone key and string encodings independently."""
import sys
import tomllib

def decode(h):
    return bytes.fromhex(h).decode("utf-8")

count = total = 0
with open(sys.argv[1], encoding="ascii") as corpus:
    for line in corpus:
        raw, *forms = line.rstrip("\n").split(" ")
        s = decode(raw)
        if len(forms) != 12 or forms[0] == "-" or forms[5] == "-":
            raise ValueError(line)
        for i, h in enumerate(forms):
            if h == "-":
                continue
            token = decode(h)
            doc, expected = (token+"=1", {s:1}) if i<5 else ("v="+token, {"v":s})
            if tomllib.loads(doc) != expected:
                raise ValueError((s,doc))
            total += 1
        count += 1
if count != 11256:
    raise ValueError(count)
try:
    tomllib.loads("t = { a = 1, 'a' = 2 }")
except tomllib.TOMLDecodeError as error:
    print("Duplicate rejected:",error)
else:
    raise ValueError("Duplicate accepted")
print(count, "inputs,", total, "successful key and string readbacks")

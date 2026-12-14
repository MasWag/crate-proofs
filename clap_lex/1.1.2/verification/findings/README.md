# Reproduction evidence for clap_lex 1.1.2

Both records below describe the unchanged crates.io release. They share the inputs and reproduction procedure on this page.

- [CLAP-LEX-001](CLAP-LEX-001.md) covers a panic after a normal end-of-input read.
- [CLAP-LEX-002](CLAP-LEX-002.md) covers the handling of empty numeric candidates.

The archive SHA-256 is `e0921b3876b3a1df8a1c9f912e7f94342458022c2e84288015893d83c4d62a79`. Its VCS metadata points to [the release source](https://github.com/clap-rs/clap/blob/db86ef6eccb2ed5ae16d3035982907692ecb10ef/clap_lex/src/lib.rs). The [source lock](../../source.lock.json) SHA-256 at reproduction was `90650f1ad9ed74f1e3e05d0b998696717a44a5132f0bd93dc15a828296746e9a`.

From `clap_lex/1.1.2` with the locked source restored, run the following command.

```sh
bash verification/findings/run.sh
```

The [runner](run.sh) checks the full source inventory with Python 3.11, then uses rustc 1.94.1 (e408947bfd200af42db322daf0fadfe7e26d3bd1) for aarch64-apple-darwin, host and target identical, default features, panic unwinding. It runs [both cases](reproduce.rs) at opt-level 0 with overflow checks and debug assertions enabled and at opt-level 3 with both disabled. Expected panic messages appear because the default panic hook runs before unwinding. Exit 0 means the observations and controls were reproduced.

On 2026-12-14 both modes reproduced both observations with exit 0. These are native tests, independent of any Aeneas model. No fix revision was tested. No issue was submitted.

| Local evidence | SHA-256 |
|---|---|
| reproduce.rs | `f1699294631fb208a3fb3e80b4cbff06b10023e560e879f5dfb3fd1d0e25d1ed` |
| run.sh | `9d8e5eed39246a3647de28bf8f1c6395d49935f36ba371b40d6faf42e17e55a9` |
| .work/findings.log (local only) | `9eec06b9e429d764f2cd0ff680ff710f966712b597a674836a0de6cc923be03e` |

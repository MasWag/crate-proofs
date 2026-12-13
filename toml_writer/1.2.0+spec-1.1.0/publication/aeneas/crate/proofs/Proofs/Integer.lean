import WriterCore
import Specs.Writer

open Aeneas Aeneas.Std
open toml_writer.integer

namespace WriterProofs.Integer

def observeRadix : Radix → WriterSpec.Base
  | .Decimal => .decimal
  | .Hexadecimal .Upper => .hexUpper
  | .Hexadecimal .Lower => .hexLower
  | .Octal => .octal
  | .Binary => .binary

def observeFormat (fmt : TomlIntegerFormat) : WriterSpec.Base :=
  observeRadix fmt.radix

def observeInteger {N : Type} (number : TomlInteger N) : N × WriterSpec.Base :=
  (number.value, observeFormat number.format)

theorem format_new :
    ∃ chosen, TomlIntegerFormat.new = Result.ok chosen ∧ observeFormat chosen = .decimal :=
  ⟨_, rfl, rfl⟩

theorem format_default :
    ∃ chosen, TomlIntegerFormat.Insts.CoreDefaultDefault.default = Result.ok chosen ∧ observeFormat chosen = .decimal :=
  ⟨_, rfl, rfl⟩

theorem as_decimal (fmt : TomlIntegerFormat) :
    ∃ chosen, fmt.as_decimal = Result.ok chosen ∧ observeFormat chosen = .decimal :=
  ⟨_, rfl, rfl⟩

theorem as_hex_upper (fmt : TomlIntegerFormat) :
    ∃ chosen, fmt.as_hex_upper = Result.ok chosen ∧ observeFormat chosen = .hexUpper :=
  ⟨_, rfl, rfl⟩

theorem as_hex_lower (fmt : TomlIntegerFormat) :
    ∃ chosen, fmt.as_hex_lower = Result.ok chosen ∧ observeFormat chosen = .hexLower :=
  ⟨_, rfl, rfl⟩

theorem as_octal (fmt : TomlIntegerFormat) :
    ∃ chosen, fmt.as_octal = Result.ok chosen ∧ observeFormat chosen = .octal :=
  ⟨_, rfl, rfl⟩

theorem as_binary (fmt : TomlIntegerFormat) :
    ∃ chosen, fmt.as_binary = Result.ok chosen ∧ observeFormat chosen = .binary :=
  ⟨_, rfl, rfl⟩

theorem integer_new {N : Type} (value : N) :
    ∃ chosen, TomlInteger.new value = Result.ok chosen ∧ observeInteger chosen = (value, .decimal) :=
  ⟨⟨value, ⟨.Decimal⟩⟩, by simp [TomlInteger.new, TomlIntegerFormat.new], rfl⟩

/-- Decimal formatting needs no ordering result. Other formats use the Rust
comparison with zero and retain both the input value and the selected radix
whenever the comparison admits the value. -/
theorem format_correct {N : Type} (ord : core.cmp.PartialOrd N I32)
    (fmt : TomlIntegerFormat) (value : N) (negative : Bool)
    (compare : observeFormat fmt ≠ .decimal → ord.lt value 0#i32 = Result.ok negative) :
    ∃ chosen, fmt.format ord value = Result.ok chosen ∧
      chosen.map observeInteger = WriterSpec.chooseInteger (observeFormat fmt) value negative := by
  refine ⟨if observeFormat fmt = .decimal ∨ negative = false then
    some ⟨value, fmt⟩ else none, ?_, ?_⟩
  · obtain ⟨radix⟩ := fmt
    cases radix with
    | Decimal => rfl
    | Hexadecimal hexCase =>
      cases hexCase <;> cases negative <;>
        simp [observeFormat, observeRadix, TomlIntegerFormat.format, compare (by decide)]
    | Octal =>
      cases negative <;>
        simp [observeFormat, observeRadix, TomlIntegerFormat.format, compare (by decide)]
    | Binary =>
      cases negative <;>
        simp [observeFormat, observeRadix, TomlIntegerFormat.format, compare (by decide)]
  · unfold WriterSpec.chooseInteger
    split <;> rfl

/-- For the integer type supported directly by the release's bound,
the standard ordering gives a numeric admissibility criterion. -/
theorem format_i32_correct (fmt : TomlIntegerFormat) (value : I32) :
    ∃ chosen, fmt.format core.cmp.PartialOrdI32 value = Result.ok chosen ∧
      chosen.map observeInteger =
        WriterSpec.chooseInteger (observeFormat fmt) value (decide (value.val < 0)) := by
  apply format_correct
  intro _
  rfl

def renderBase {N W : Type} (renderer : RenderInteger W N) (base : WriterSpec.Base) :=
  match base with
  | .decimal => renderer.decimal
  | .hexUpper => renderer.hex_upper
  | .hexLower => renderer.hex_lower
  | .octal => renderer.octal
  | .binary => renderer.binary

private theorem propagate_fmt_result {W : Type}
    (rendered : Result ((core.result.Result Unit core.fmt.Error) × W)) :
    (do
      let (r, writer) ← rendered
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => Result.ok (.Ok (), writer)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame core.fmt.Error) residual
        Result.ok (err, writer)) = rendered := by
  calc
    _ = rendered >>= pure := by
      congr 1
      funext result
      rcases result with ⟨_ | _, state⟩ <;>
        simp [pure, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
    _ = rendered := bind_pure rendered

/-- The renderer chosen by the stored format receives the original value. Its
return code and state pass through the dispatcher unchanged. -/
theorem dispatch_integer_correct {N W : Type} (renderer : RenderInteger W N)
    (value : N) (fmt : TomlIntegerFormat) (writer : W) :
    dispatch_integer renderer value fmt writer =
      renderBase renderer (observeFormat fmt) writer value := by
  obtain ⟨radix⟩ := fmt
  cases radix with
  | Hexadecimal hexCase =>
    cases hexCase <;> apply propagate_fmt_result
  | _ => apply propagate_fmt_result

end WriterProofs.Integer

import WriterCore

open Aeneas Aeneas.Std

namespace WriterProofs.Tokens

/-! Each operation delegates exactly one token to the sink. Equality preserves
the sink's whole result, including the formatting status and resulting state
when the sink reports an error. -/

theorem open_table_header {W : Type} (sink : toml_writer.core.fmt.Write W) (writer : W) :
    toml_writer.write.open_table_header sink writer = sink.write_str writer (toStr "[") :=
  rfl

theorem close_table_header {W : Type} (sink : toml_writer.core.fmt.Write W) (writer : W) :
    toml_writer.write.close_table_header sink writer = sink.write_str writer (toStr "]") :=
  rfl

theorem open_array_of_tables_header {W : Type} (sink : toml_writer.core.fmt.Write W) (writer : W) :
    toml_writer.write.open_array_of_tables_header sink writer = sink.write_str writer (toStr "[[") :=
  rfl

theorem close_array_of_tables_header {W : Type} (sink : toml_writer.core.fmt.Write W) (writer : W) :
    toml_writer.write.close_array_of_tables_header sink writer = sink.write_str writer (toStr "]]") :=
  rfl

theorem open_inline_table {W : Type} (sink : toml_writer.core.fmt.Write W) (writer : W) :
    toml_writer.write.open_inline_table sink writer = sink.write_str writer (toStr "{") :=
  rfl

theorem close_inline_table {W : Type} (sink : toml_writer.core.fmt.Write W) (writer : W) :
    toml_writer.write.close_inline_table sink writer = sink.write_str writer (toStr "}") :=
  rfl

theorem open_array {W : Type} (sink : toml_writer.core.fmt.Write W) (writer : W) :
    toml_writer.write.open_array sink writer = sink.write_str writer (toStr "[") :=
  rfl

theorem close_array {W : Type} (sink : toml_writer.core.fmt.Write W) (writer : W) :
    toml_writer.write.close_array sink writer = sink.write_str writer (toStr "]") :=
  rfl

theorem key_sep {W : Type} (sink : toml_writer.core.fmt.Write W) (writer : W) :
    toml_writer.write.key_sep sink writer = sink.write_str writer (toStr ".") :=
  rfl

theorem keyval_sep {W : Type} (sink : toml_writer.core.fmt.Write W) (writer : W) :
    toml_writer.write.keyval_sep sink writer = sink.write_str writer (toStr "=") :=
  rfl

theorem val_sep {W : Type} (sink : toml_writer.core.fmt.Write W) (writer : W) :
    toml_writer.write.val_sep sink writer = sink.write_str writer (toStr ",") :=
  rfl

theorem space {W : Type} (sink : toml_writer.core.fmt.Write W) (writer : W) :
    toml_writer.write.space sink writer = sink.write_str writer (toStr " ") :=
  rfl

theorem open_comment {W : Type} (sink : toml_writer.core.fmt.Write W) (writer : W) :
    toml_writer.write.open_comment sink writer = sink.write_str writer (toStr "#") :=
  rfl

theorem newline {W : Type} (sink : toml_writer.core.fmt.Write W) (writer : W) :
    toml_writer.write.newline sink writer = sink.write_str writer (toStr "\n") :=
  rfl

end WriterProofs.Tokens

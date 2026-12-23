pub trait TomlWrite: core::fmt::Write {
    fn open_table_header(&mut self) -> core::fmt::Result {
        open_table_header(self)
    }
    fn close_table_header(&mut self) -> core::fmt::Result {
        close_table_header(self)
    }

    fn open_array_of_tables_header(&mut self) -> core::fmt::Result {
        open_array_of_tables_header(self)
    }
    fn close_array_of_tables_header(&mut self) -> core::fmt::Result {
        close_array_of_tables_header(self)
    }

    fn open_inline_table(&mut self) -> core::fmt::Result {
        open_inline_table(self)
    }
    fn close_inline_table(&mut self) -> core::fmt::Result {
        close_inline_table(self)
    }

    fn open_array(&mut self) -> core::fmt::Result {
        open_array(self)
    }
    fn close_array(&mut self) -> core::fmt::Result {
        close_array(self)
    }

    fn key_sep(&mut self) -> core::fmt::Result {
        key_sep(self)
    }

    fn keyval_sep(&mut self) -> core::fmt::Result {
        keyval_sep(self)
    }

    /// Write an encoded TOML key
    ///
    /// To customize the encoding, see [`TomlStringBuilder`][crate::TomlStringBuilder].
    fn key(&mut self, value: impl crate::WriteTomlKey) -> core::fmt::Result {
        value.write_toml_key(self)
    }

    /// Write an encoded TOML scalar value
    ///
    /// To customize the encoding, see
    /// - [`TomlStringBuilder`][crate::TomlStringBuilder]
    /// - [`TomlIntegerFormat`][crate::TomlIntegerFormat]
    ///
    /// <div class="warning">
    ///
    /// For floats, this preserves the sign bit for [`f32::NAN`] / [`f64::NAN`] for the sake of
    /// format-preserving editing.
    /// However, in most cases the sign bit is indeterminate and outputting signed NANs can be a
    /// cause of non-repeatable behavior.
    ///
    /// For general serialization, you should discard the sign bit.  For example:
    /// ```
    /// # let mut v = f64::NAN;
    /// if v.is_nan() {
    ///     v = v.copysign(1.0);
    /// }
    /// ```
    ///
    /// </div>
    fn value(&mut self, value: impl crate::WriteTomlValue) -> core::fmt::Result {
        value.write_toml_value(self)
    }

    fn val_sep(&mut self) -> core::fmt::Result {
        val_sep(self)
    }

    fn space(&mut self) -> core::fmt::Result {
        space(self)
    }

    fn open_comment(&mut self) -> core::fmt::Result {
        open_comment(self)
    }

    fn newline(&mut self) -> core::fmt::Result {
        newline(self)
    }
}

impl<W> TomlWrite for W where W: core::fmt::Write {}

fn open_table_header<W: core::fmt::Write + ?Sized>(writer: &mut W) -> core::fmt::Result {
    writer.write_str("[")
}

fn close_table_header<W: core::fmt::Write + ?Sized>(writer: &mut W) -> core::fmt::Result {
    writer.write_str("]")
}

fn open_array_of_tables_header<W: core::fmt::Write + ?Sized>(writer: &mut W) -> core::fmt::Result {
    writer.write_str("[[")
}

fn close_array_of_tables_header<W: core::fmt::Write + ?Sized>(writer: &mut W) -> core::fmt::Result {
    writer.write_str("]]")
}

fn open_inline_table<W: core::fmt::Write + ?Sized>(writer: &mut W) -> core::fmt::Result {
    writer.write_str("{")
}

fn close_inline_table<W: core::fmt::Write + ?Sized>(writer: &mut W) -> core::fmt::Result {
    writer.write_str("}")
}

fn open_array<W: core::fmt::Write + ?Sized>(writer: &mut W) -> core::fmt::Result {
    writer.write_str("[")
}

fn close_array<W: core::fmt::Write + ?Sized>(writer: &mut W) -> core::fmt::Result {
    writer.write_str("]")
}

fn key_sep<W: core::fmt::Write + ?Sized>(writer: &mut W) -> core::fmt::Result {
    writer.write_str(".")
}

fn keyval_sep<W: core::fmt::Write + ?Sized>(writer: &mut W) -> core::fmt::Result {
    writer.write_str("=")
}

fn val_sep<W: core::fmt::Write + ?Sized>(writer: &mut W) -> core::fmt::Result {
    writer.write_str(",")
}

fn space<W: core::fmt::Write + ?Sized>(writer: &mut W) -> core::fmt::Result {
    writer.write_str(" ")
}

fn open_comment<W: core::fmt::Write + ?Sized>(writer: &mut W) -> core::fmt::Result {
    writer.write_str("#")
}

fn newline<W: core::fmt::Write + ?Sized>(writer: &mut W) -> core::fmt::Result {
    writer.write_str("\n")
}

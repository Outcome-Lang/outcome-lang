// Facts supplied once by the compiler to a project's codestyles.ol.
// Paths are relative to the policy directory, with forward slashes. Imported
// files outside that directory have absolute paths. std/ modules are excluded.
input source_file(path: str)
input source_string(file: str, line: int, column: int, context: str, value: str)
input source_element(file: str, line: int, column: int, tag: str)
input source_attribute(file: str, line: int, column: int, name: str, kind: str, value: str)
input source_declaration(file: str, line: int, column: int, kind: str, name: str)
input source_import(file: str, line: int, column: int, target: str)

// Any emitted violation rejects the source. Use the supplied file/line/column
// to point at the offending syntax. More than one message may name a location.
output violation(file: str, line: int, column: int, message: str)

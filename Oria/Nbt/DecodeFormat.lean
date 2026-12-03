module

public import Oria.Nbt.Description
public import Oria.Nbt.Format

namespace Oria.Nbt

open Std

/-- Native tag name as used in a schema or a decoder error. -/
public def Tag.format : Tag → Format
  | .byte => "byte" | .short => "short" | .int => "int" | .long => "long"
  | .float => "float" | .double => "double" | .string => "string"
  | .byteArray => "byte array" | .intArray => "int array" | .longArray => "long array"
  | .list => "list" | .compound => "compound"

mutual
  private def schemaDoc : Schema → Format
    | .atom t => t.format
    | .boolean => "bool"
    | .enumeration cases => Format.group (Format.joinSep (cases.map (fun s => (Key.mk s).format)) (" |" ++ Format.line))
    | .list s => "[" ++ schemaDoc s ++ "]"
    | .record fs => Format.group ("{" ++ Format.nest 2 (Format.joinSep (fieldDocs fs) ("," ++ Format.line)) ++ "}")
    | .variant cs => Format.group (Format.joinSep (caseDocs cs) (" |" ++ Format.line))
  termination_by s => sizeOf s

  private def fieldDocs : List (String × Schema) → List Format
    | [] => []
    | (name, ty) :: rest => ((Key.mk name).format ++ ": " ++ schemaDoc ty) :: fieldDocs rest
  termination_by xs => sizeOf xs

  private def argDocs : List Schema → List Format
    | [] => []
    | s :: ss => schemaDoc s :: argDocs ss
  termination_by xs => sizeOf xs

  private def caseDocs : List (String × List Schema) → List Format
    | [] => []
    | (name, args) :: rest => ((Key.mk name).format ++ "(" ++ Format.nest 2
        (Format.joinSep (argDocs args) ("," ++ Format.line)) ++ ")") :: caseDocs rest
  termination_by xs => sizeOf xs
end

/-- Render the native shape, including nested field types and constructor arguments. -/
public def Schema.format (s : Schema) : Format := private_decl% schemaDoc s

public def DecodeIssue.format : DecodeIssue → Format
  | .tag expected actual => "expected " ++ expected.format ++ ", got " ++ actual.format
  | .missingField => "missing field"
  | .unknownConstructor name => "unknown constructor " ++ (Key.mk name).format
  | .constructorKeys count => "expected one constructor key, got " ++ toString count
  | .arity expected actual =>
      "expected " ++ toString expected ++ " constructor arguments, got " ++ toString actual
  | .boolean value => "expected 0b or 1b, got " ++ toString value ++ "b"

public def DecodeError.format (error : DecodeError) : Format :=
  Format.group (formatSuffix "$" error.path ++ ":" ++ Format.nest 2 (Format.line ++ error.reason.format))

public def DecodeError.pretty (error : DecodeError) (width : Nat) : String :=
  error.format.pretty width

end Oria.Nbt

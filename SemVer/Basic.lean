/-
Copyright (c) 2025, 2026 Stefan Kusterer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This file refers to version 2.0.0 of Semantic Versioning (https://semver.org)
which is published under Creative Commons ― CC BY 3.0 license.
-/

/-!
# SemVer.Basic - Types for Version Numbers

[Semantic Versioning](https://semver.org) defines a grammar for versions and precedence rules for two version.

`Basic.lean` provides the types for the the left-hand side of a grammar rules in
[Backus–Naur Form Grammar for Valid SemVer Versions](https://semver.org/#backusnaur-form-grammar-for-valid-semver-versions).
-/

section Accessories

namespace String.Slice

/--
`String.Slice` has no `Repr` but uses `ToString` instead.
However, the default implementation does not provide the surrounding quotes (") and that's
an own instance is provided that overrides the default.

Before defining an instance for `Repr String.Slice`:
```
#synth (Repr String.Slice) -- failed to synthesize Repr Slice
#synth (ToString String.Slice) -- instToString
#eval "abc" -- "abc"
#eval "abc".toSlice -- abc without surrounding quotes
```

After defining the own instance:
```
#synth (Repr String.Slice) -- instRepr_semVer
#eval "abc".toSlice -- "abc" with surrounding quotes
```
-/
instance : Repr String.Slice where
  reprPrec s _ := s.toString.quote

/--
Returns the `n` preceding characters of `s` in underlying string as `String.Slice`.
If there are less then `n` characters before `s`, all characters preceding `s` are returned.
```
def s : String.Slice := "red green blue".slice ⟨⟨4⟩, by decide⟩ ⟨⟨9⟩, by decide⟩ (by decide)

#eval s -- "green"
#eval s.getPrefixn 2 -- "d "
#eval s.getPrefixn 10 -- "red "
```
-/
def getPrefixn (s : String.Slice) (n : Nat) : String.Slice :=
  let p := s.startInclusive.prevn n
  have : p ≤ s.startInclusive := by
    unfold p
    exact String.Pos.prevn_le
  s.str.slice p s.startInclusive this

/--
Returns the full prefix of `s` (i.e. all characters before `s`) in the underlying string
as `String.Slice`.
-/
def getPrefix (s : String.Slice) : String.Slice :=
  have : s.str.startPos ≤ s.startInclusive := by
    simp only [String.Pos.startPos_le]
  s.str.slice s.str.startPos s.startInclusive this

/--
Returns the `n` succeeding characters of `s` in underlying string as `String.Slice`.
If there are less then `n` characters after `s`, all characters following `s` are returned.
```
def s : String.Slice := "red green blue".slice ⟨⟨4⟩, by decide⟩ ⟨⟨9⟩, by decide⟩ (by decide)

#eval s -- "green"
#eval s.getSuffixn 2 -- " b"
#eval s.getSuffixn 10 -- " blue"
```
-/
def getSuffixn (s : String.Slice) (n : Nat) : String.Slice :=
  let p := s.endExclusive.nextn n
  have : s.endExclusive ≤ p := by
    unfold p
    exact String.Pos.le_nextn
  s.str.slice s.endExclusive p this

/--
Returns the full suffix of `s` (i.e. all characters after `s`) within the underlying string
as `String.Slice`.
-/
def getSuffix (s : String.Slice) : String.Slice :=
  have : s.endExclusive ≤ s.str.endPos := String.Pos.le_endPos s.endExclusive
  s.str.slice s.endExclusive s.str.endPos this

end String.Slice
end Accessories

section ParserErrors

/--
If parsing fails, a `ParserError` is returned. In that, `message` gives an explanation of the error
and `input` optionally provides the section of the input string that could not be parsed and thus
caused the error.
-/
structure ParserError where
  message : String
  input: Option String.Slice := none
deriving Repr, BEq

namespace ParserError

/--
Returns a formatted string that contains the error message some context if some slice is provided.
-/
def toString (e : ParserError) : String :=
  match e.input with
  | some slice => s!"error in '{slice}' (after '{slice.getPrefixn 10}', before '{slice.getSuffixn 10}'): {e.message}"
  | none => e.message

instance : ToString ParserError := ⟨toString⟩

/--
Defines a default with "unknown error" as message and no `input`.
-/
instance : Inhabited ParserError := ⟨{message := "unknown error"}⟩

end ParserError
end ParserErrors

section ParserResults

/--
Parsers return a `ParserResult`. If parsing was successful, some value of type `α` is included,
which has by retrieved from the input. If the input was incorrect, `ParserResult` is wrapper of a `ParserError`.
-/
inductive ParserResult (α : Type) where
  | success : α → ParserResult α
  | failure : ParserError → ParserResult α
deriving Repr, BEq

/--
Defines a default for `ParserResult α` based on the default of `ParserError`.
-/
instance {α : Type} : Inhabited (ParserResult α) := ⟨.failure default⟩

namespace ParserResult

def toString {α : Type} [ToString α] (res : ParserResult α) : String :=
  match res with
  | .success val => ToString.toString val
  | .failure error => ToString.toString error

instance {α : Type} [ToString α] : ToString (ParserResult α) := ⟨toString⟩

/--
Returns `true` iff the `ParserResult` results from a successful parser call.
-/
def isSuccess {α : Type} (res : ParserResult α) : Bool :=
  match res with
  | .success _ => true
  | .failure _ => false

/--
Converts a parser result of type `ParserResult α` into a value if type
`Option α` that is `none` in case of failure and some result if parsing was successful.
-/
def to? {α : Type} (res : ParserResult α) : Option α :=
  match res with
  | .success s => s
  | .failure _ => none

/--
Unwraps the value from a `.success`ful parser result and
panics if a `ParserResult` with a `.failure` is provided.
-/
def to! {α : Type} [Inhabited α] (res : ParserResult α) : α :=
  match res with
  | .success s => s
  | .failure e => panic s!"no parser result due to {e}"

/--
Converts the value from a `success`ful parser result
into an term of `IO α` and throws an error, if a
`ParserResult` with `.failure` is provided.
-/
def toIO! {α : Type} (res : ParserResult α) : IO α := do
  match res with
  | .success s => return s
  | .failure e => throw (IO.userError e.toString)

end ParserResult
end ParserResults

section Parsers

/--
A `Parser` provides function `parse` that takes a `String.Slice` as input and returns
a `ParserResult`.
-/
class Parser (α: Type) where
  parse (s : String.Slice) : ParserResult α

/--
A `SplitMapParser` implements `parse` by splitting the provided `String.Slice` based
on separator `sep` and mapping `Parser α` to each sub-slice.
-/
class SplitMapParser (α : Type) [Parser α] (β : Type → Type)  where
  parse (s : String.Slice) (sep : Char) : ParserResult (β α)

end Parsers

section NonEmptyLists

/--
Defines non-empty lists as subtype of `List`.
-/
def NonEmptyList (α : Type) : Type := {l: List α // !l.isEmpty}

namespace NonEmptyList

instance (α : Type) [DecidableEq α] : DecidableEq (NonEmptyList α) :=
  Subtype.instDecidableEq

/--
Provides a representation for a non-empty list so that `#eval` can be used.
-/
def repr {α : Type} [Repr α] (a : NonEmptyList α) (n : Nat) : Std.Format := List.repr a.val n

instance (α : Type) [Repr α] : Repr (NonEmptyList α) :=  ⟨repr⟩

/--
_Less-than_-relation for non-empty lists, which is `List.lt` applied to the
two lists (lexicographic ordering of lists with respect to an ordering on their elements).
-/
def lt {α: Type} [LT α] (a b : NonEmptyList α) : Prop := a.val.lt b.val

instance (α : Type) [LT α] : LT (NonEmptyList α) := ⟨lt⟩

/--
Decidable _less-than_ for `NonEmptyList`.
-/
def decLt {α: Type} [DecidableEq α] [LT α] [DecidableLT α] (a b : NonEmptyList α) :
  Decidable (a < b) := List.decidableLT a.val b.val

instance (α : Type) [DecidableEq α] [LT α] [DecidableLT α] :
  DecidableLT (NonEmptyList α) := decLt

/--
Renders a non-empty list as string with its elements separated by ".".

For instance,
```lean
#eval toDotSeparatedString (⟨[0, 1, 2, 3, 4], rfl⟩ : NonEmptyList Nat)
```
results in `"0.1.2.3.4"`.
-/
def toDotSeparatedString {α : Type} [ToString α] (a : NonEmptyList α) : String :=
  String.intercalate "." (a.val.map (fun a => ToString.toString a))

/--
Parses the given string slice and, if possible, returns a result containing
a non-empty list of terms of type `α`.
-/
def parse (α : Type) [Parser α] (s : String.Slice) (sep : Char) :
  ParserResult (NonEmptyList α) :=
  match mapParser (s.split sep).toList with
  | .success res =>
    if h : !res.isEmpty then
      .success ⟨res, h⟩
    else
      .failure default
  | .failure e => .failure e
  where mapParser {α : Type} [Parser α] (slices : List String.Slice) :
    ParserResult (List α) :=
    match slices with
    | s::tail =>
      match Parser.parse s with
      | .success res =>
        match mapParser tail with
        | .success lres => .success (res::lres)
        | .failure e => .failure e
      | .failure e => .failure e
    | [] => .success []

instance {α : Type} [Parser α] : SplitMapParser α NonEmptyList := ⟨parse α⟩

end NonEmptyList
end NonEmptyLists

section NonEmptyStrings

/--
Defines non-empty strings as subtype of `String`.

They ensure that the requirement "Identifiers MUST NOT be empty." fulfilled that
is stated as [item #9 in semver.org](https://semver.org/#spec-item-9).
-/
def NonEmptyString : Type := { s : String // !s.isEmpty }


namespace NonEmptyString

theorem eq_of_val_eq  : ∀ {s t : NonEmptyString}, Eq s.val t.val → Eq s t
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

theorem val_eq_of_eq {s t : NonEmptyString} (h : Eq s t) : Eq s.val t.val :=
  h ▸ rfl

instance instDecidableEqNonEmptyString : DecidableEq NonEmptyString := fun s t => {
  decide := decide (Eq s.val t.val)
  reflects_decide :=
    match instDecidableEqString s.val t.val with
    | isTrue  h => eq_of_val_eq h
    | isFalse h => fun h' => absurd (val_eq_of_eq h') h
}

instance : BEq NonEmptyString where
  beq := fun (s t : NonEmptyString) ↦ s.val == t.val

instance : ToString NonEmptyString where
  toString := fun (s : NonEmptyString) ↦ s.val

instance : Repr NonEmptyString where
  reprPrec := fun (s : NonEmptyString) (n : Nat) ↦ Repr.reprPrec s.val n

/--
_Less-than_-relation for non-empty strings.
-/
def lt (a b : NonEmptyString) : Prop := a.val < b.val

instance instLT : LT NonEmptyString := ⟨lt⟩

/--
`decLt` is the decidable `<`-relation for non-empty strings, which
allows for comparing two non-empty strings as in
```
#eval decLt (⟨"abc", rfl⟩ : NonEmptyString) (⟨"bcd", rfl⟩ : NonEmptyString)
```
-/
def decLt (a b : NonEmptyString) : Decidable (a < b) :=
  String.decidableLT a.val b.val

instance decidableLT (a b : NonEmptyString) : Decidable (a < b) := decLt a b

/--
Parses a given string slice and returns a result containing a non-empty string if possible
and a result that wraps a `ParserError` otherwise.
-/
def parse (s : String.Slice) : ParserResult NonEmptyString :=
  let str := s.toString
  if h: !str.isEmpty then
    .success ⟨str, h⟩
  else
    .failure {
      message := "string must not be empty",
      input := s
    }

instance : Parser NonEmptyString := ⟨parse⟩

end NonEmptyString
end NonEmptyStrings

section Digits

namespace Char

/--
Converts a character representing a digit for base ten (10)
to the natural number corresponding to this digit - for other
characters `none` is returned.

This implementation is seemingly better suited for proofs compared to e.g.
```
def toDigit? (c: Char) : Option Nat :=
  if c.isDigit then
    some (c.toNat - '0'.toNat)
  else
    none
```
-/
def toDigit? : Char → Option Nat
  | '0' =>  some 0
  | '1' =>  some 1
  | '2' =>  some 2
  | '3' =>  some 3
  | '4' =>  some 4
  | '5' =>  some 5
  | '6' =>  some 6
  | '7' =>  some 7
  | '8' =>  some 8
  | '9' =>  some 9
  |  _  => none

/--
Is an alternative implementation to the standard function `Char.isDigit`
that is based on `Char.toDigit?`.

This implementation appears to be better suited for proofs than `Char.isDigit`.
-/
def isDigit' (c : Char) : Bool :=
  match c.toDigit? with
  | .some _ => true
  | .none   => false

/--
Returns the digit as natural number for a given character that is known to
be one of '0', '1' ... '9'
-/
def toDigit (c : Char) (h: c.isDigit') : Nat :=
  match g: c.toDigit? with
  | .some n => n
  | .none   => by -- impossible
    unfold isDigit' at h
    simp only [g, Bool.false_eq_true] at h

/--
Converts a digit to a natural number and panics for characters
that are not digits (for base ten).
-/
def toDigit! (c : Char) : Nat :=
  match c.toDigit? with
  | .some n => n
  | .none => panic! s!"'{c}' is not a digit!"

end Char

/--
Returns `true` if the `NonEmptyString` that is provided as input only contains
digits (for base ten). It is based on `Char.isDigit'`, so that it easier to
work with it in proofs.

Hence it is used here instead of shorter implementations like
```
def NonEmptyString.hasOnlyDigits (nes: NonEmptyString) : Bool := nes.val.isNat
```
-/
def NonEmptyString.hasOnlyDigits (nes: NonEmptyString) : Bool := nes.val.toList.all Char.isDigit'

/--
Defines a subtype of `NonEmptyString` with the restriction that all
characters must be digits (for base ten).

This is used for the definitions
```text
  <digits> ::= <digit>
            | <digit> <digits>

  <digit> ::= "0"
            | <positive digit>

  <positive digit> ::= "1" | "2" | "3" | "4" | "5" | "6" | "7" | "8" | "9"
```
(see https://semver.org/#backusnaur-form-grammar-for-valid-semver-versions).
-/
def Digits : Type := { nes : NonEmptyString // nes.hasOnlyDigits}

deriving instance DecidableEq, BEq, ToString, Repr for Digits

namespace Digits

/--
Converts a non-empty string of digits to `Nat`.

Also here, shorter implementations exists like
```lean
def toNat (nes: NonEmptyString) : Nat := nes.val.toNat!
```
However, for direct use in proofs, this implementation appears
as preferable.
-/
def toNat (d : Digits) : Nat := d.val.val.foldl (fun acc => fun c => acc * 10 + c.toDigit!) 0

/--
_Less-than_-relation for digits, which is based on `Nat` (and not `String`)
as defined in https://semver.org/ under 4.1:
```text
Identifiers consisting of only digits are compared numerically.
```
This means that the _canonical injection_ `fun (a : Digits) => a.val`
is **not** a strictly increasing function as the following example shows:
```lean
def a : NonEmptyString := ⟨"23", rfl⟩
def b : NonEmptyString := ⟨"123", rfl⟩
#eval b < a -- true

def a' : Digits := ⟨a, rfl⟩
def b' : Digits := ⟨b, rfl⟩
#eval a' < b' -- true
```
-/
def lt (a b : Digits) := a.toNat < b.toNat

instance instLT : LT Digits := ⟨lt⟩

/--
Decidable _less-than_ for `Digits`.
-/
def decLt (a b : Digits) : Decidable (a < b) :=
  if h: a.toNat < b.toNat then
    .isTrue h
  else
    .isFalse h

instance decidableLT (a b : Digits) : Decidable (a < b) := decLt a b

/--
Converts a string slice into `Digits` if possible - wrapped into a
`ParserResult`.
-/
def parse (s: String.Slice) : ParserResult Digits :=
  let str := s.toString
  if h1: !str.isEmpty then
    let nes : NonEmptyString := ⟨str, h1⟩
    if h2 : nes.hasOnlyDigits then
      .success ⟨nes, h2⟩
    else
      .failure {
        message := "input string contains non-digit characters",
        input := s
      }
  else
    .failure {
      message := "input string must not be empty",
      input := s
    }

instance : Parser Digits := ⟨parse⟩

end Digits
end Digits

section NumericIdentifiers

/--
Detects if a given term of type `Digits` has a leading zero.

https://semver.org/ forbids leading zeros for both, numbers
in the version _core_ and numeric identifiers.
-/
def Digits.hasNoLeadingZeros (d: Digits) : Bool :=
  match d.val.val.toList with
  | c::(_::_) => c != '0'
  | _ => true

/--
Numeric identifiers are sequences of digits without leading zeros.

Examples: Strings `"1234"` and `"0"` are valid numeric identifiers
while `"01"` is not.

This is used for the definition
```text
  <numeric identifier> ::= "0"
                        | <positive digit>
                        | <positive digit> <digits>
```
(see https://semver.org/#backusnaur-form-grammar-for-valid-semver-versions).
-/
def NumIdent : Type := { d: Digits // d.hasNoLeadingZeros }

deriving instance DecidableEq, BEq, ToString, Repr for NumIdent

namespace NumIdent

/--
Converts a numeric identifier to a natural number.
-/
def toNat (n : NumIdent) : Nat := n.val.toNat

/--
_Less-than_-relation for numerical identifiers, which is based on their
value as natural number and not as strings.
-/
def lt (a b : NumIdent) : Prop := a.toNat < b.toNat
instance : LT NumIdent := ⟨lt⟩

/--
Decidable _less-than_ for `NumIdent`.
-/
def decLt (a b : NumIdent) : Decidable (a < b) := Digits.decLt a.val b.val

instance decidableLT (a b : NumIdent) : Decidable (a < b) := decLt a b

/--
Parses string slices into `NumIdent` wrapped into a `ParserResult`
if possible.
-/
def parse (s : String.Slice) : ParserResult NumIdent  :=
  match Digits.parse s with
  | .success dig =>
    let lz := dig.hasNoLeadingZeros
    match g : lz with
    | true => .success ⟨dig,g⟩
    | false => .failure {
        message := "numeric identifiers must not have leading zeros",
        input := s
      }
  | .failure e => .failure e

instance : Parser NumIdent := ⟨parse⟩

end NumIdent
end NumericIdentifiers

section Identifiers

/--
Checks if a character is allowed for identifiers, i.e. it is either
an letter (upper or lowercase), a digit (for base 10) or '-'.

This is used for the definition
```text
  <identifier character> ::= <digit>
                          | <non-digit>
  <non-digit> ::= <letter>
              | "-"

  <digits> ::= <digit>
            | <digit> <digits>

  <digit> ::= "0"
            | <positive digit>

  <positive digit> ::= "1" | "2" | "3" | "4" | "5" | "6" | "7" | "8" | "9"

  <letter> ::= "A" | "B" | "C" | "D" | "E" | "F" | "G" | "H" | "I" | "J"
             | "K" | "L" | "M" | "N" | "O" | "P" | "Q" | "R" | "S" | "T"
             | "U" | "V" | "W" | "X" | "Y" | "Z" | "a" | "b" | "c" | "d"
             | "e" | "f" | "g" | "h" | "i" | "j" | "k" | "l" | "m" | "n"
             | "o" | "p" | "q" | "r" | "s" | "t" | "u" | "v" | "w" | "x"
             | "y" | "z"
```
(see https://semver.org/#backusnaur-form-grammar-for-valid-semver-versions).
-/
def Char.isAllowedForIdentifier (chr : Char) : Bool :=
  chr.isAlphanum || chr == '-'

/--
Checks if a `NonEmptyString` only contains characters that are allowed for identifiers.

The shorter implementation
```
def NonEmptyString.isAllowedAsIdentifier (s: NonEmptyString) : Bool :=
  s.val.all Char.isAllowedForIdentifier
```
does not work for statements like
```
example : NonEmptyString.isAllowedAsIdentifier ⟨"12ab", by decide⟩ == true := by decide
```
with `by decide` as proof but requires seemingly a more sophisticated proof.
-/
def NonEmptyString.isAllowedAsIdentifier (s: NonEmptyString) : Bool :=
  checkCharacters s.val.toList
  where checkCharacters : (List Char) → Bool
  | chr::tail => chr.isAllowedForIdentifier && checkCharacters tail
  | [] => true

example : NonEmptyString.isAllowedAsIdentifier ⟨"12ab", by decide⟩ == true := by decide

/--
Defines the base type for the different kinds of identifiers.
-/
def Ident : Type := { s: NonEmptyString // s.isAllowedAsIdentifier }

deriving instance DecidableEq, BEq, ToString, Repr for Ident

namespace Ident

/--
Defines the _less-than_-relation for `Ident`.
-/
def lt (a b : Ident) : Prop := a.val < b.val

instance : LT Ident := ⟨lt⟩

/--
Decidable _less-than_ for `Ident`.
-/
def decLt (a b : Ident) : Decidable (a < b) := NonEmptyString.decLt a.val b.val

instance decidableLT (a b : Ident) : Decidable (a < b) := decLt a b

/--
Parses the given string slice and if it is not empty and contains only allowed
characters, returns an `Ident` wrapped in a `ParserResult`.
-/
def parse (s : String.Slice) : ParserResult Ident :=
  match NonEmptyString.parse s  with
  | .failure e => .failure e
  | .success nes =>
    match g : nes.isAllowedAsIdentifier with
    | true => .success ⟨nes, g⟩
    | false =>
      .failure {
        message := "a character in the input is not in [0-9A-Za-z-]",
        input := s
      }

instance : Parser Ident := ⟨parse⟩

end Ident
end Identifiers

section AlphaNumericIdentifiers

/--
Returns `true` iff the character is allowed for identifiers but is not a digit,
i.e. is in `[A-Za-z\-]`.

This is used for
```text
  <alphanumeric identifier> ::= <non-digit>
                              | <non-digit> <identifier characters>
                              | <identifier characters> <non-digit>
                              | <identifier characters> <non-digit> <identifier characters>
```
(see https://semver.org/#backusnaur-form-grammar-for-valid-semver-versions).
-/
def Char.isAllowedAndNonDigit (chr: Char) : Bool := chr.isAlpha || chr = '-'

/--
Returns `true` iff at least one character in the given identifier is not a digit.

Again, there are shorter implementation such as
```
def Ident.hasNonDigit (i: Ident) : Bool :=
  i.val.val.any Char.isAllowedAndNonDigit
```
but they less convenient in proofs.
-/
def Ident.hasNonDigit (i: Ident) : Bool :=
  checkCharacters i.val.val.toList
  where checkCharacters : (List Char) → Bool
    | chr::tail => chr.isAllowedAndNonDigit || checkCharacters tail
    | [] => false

/--
Show that `"12ab"` has non-digits via a very short proof.
-/
example : Ident.hasNonDigit ⟨⟨"12ab", by decide⟩, by decide⟩ := by
  simp only [Ident.hasNonDigit]
  rfl

/--
`AlphanumIdent` is the type for alphanumeric identifiers.
-/
def AlphanumIdent : Type := { i : Ident // i.hasNonDigit }

instance : DecidableEq AlphanumIdent := Subtype.instDecidableEq

deriving instance BEq, ToString, Repr for AlphanumIdent

namespace AlphanumIdent

/--
Defines the _less-than_-relation for `AlphanumIdent`.
-/
def lt (a b : AlphanumIdent) : Prop := a.val < b.val

instance : LT AlphanumIdent := ⟨lt⟩

/--
Decidable _less-than_ for `AlphanumIdent`.
-/
def decLt (a b : AlphanumIdent) : Decidable (a < b) :=
  Ident.decLt a.val b.val

instance decidableLT (a b : AlphanumIdent) : Decidable (a < b) := decLt a b

/--
Parses the given string slice and if it is a valid alphanumeric identifier,
returns it wrapped in a `ParserResult`.
-/
def parse (s : String.Slice) : ParserResult AlphanumIdent :=
  match Ident.parse s with
  | .success id =>
    if g : id.hasNonDigit then
      .success ⟨id,g⟩
    else
      .failure {
        message := "alphanumeric identifier must contain a non-digit character",
        input := s
      }
  | .failure e => .failure e

end AlphanumIdent
end AlphaNumericIdentifiers

section BuildIdentifiers

/--
Defines build-identifiers in accordance with
```text
  <build identifier> ::= <alphanumeric identifier>
                      | <digits>
```
(see https://semver.org/#backusnaur-form-grammar-for-valid-semver-versions).
-/
inductive BuildIdent where
  | alphanumIdent (val : AlphanumIdent) : BuildIdent
  | digits (val : Digits) : BuildIdent

deriving instance DecidableEq, BEq, Repr for BuildIdent

namespace BuildIdent

/--
Returns the string representation of a build identifier.
-/
def toString : BuildIdent → String
  | alphanumIdent val => (ToString.toString val)
  | digits val => (ToString.toString val)

instance : ToString BuildIdent := ⟨toString⟩

/--
Parses the given string slice and if it is a valid build identifier,
returns it wrapped in a `ParserResult`.
-/
def parse (s : String.Slice) : ParserResult BuildIdent :=
  match AlphanumIdent.parse s with
  | .success val => .success (alphanumIdent val)
  | .failure e1 =>
    match Digits.parse s with
    | .success val => .success (digits val)
    | .failure e2 => .failure {
        message := s!"neither alphanumeric identifier nor digits found because\n1. {e1.message} or\n2. {e2.message}"
        input := s
      }

instance : Parser BuildIdent := ⟨parse⟩

end BuildIdent

/--
Defines dot-separated build identifiers as non-empty lists of `BuildIdent`s in accordance with
```text
  <dot-separated build identifiers> ::= <build identifier>
                                    | <build identifier> "." <dot-separated build identifiers>
```
(see https://semver.org/#backusnaur-form-grammar-for-valid-semver-versions).
-/
def DotSepBuildIdents : Type := NonEmptyList BuildIdent

deriving instance DecidableEq, BEq, Repr for DotSepBuildIdents

/--
Defines a default value for `DotSepBuildIdents` so that `to!`
can be used on `ParserResult DotSepBuildIdents`.
-/
instance : Inhabited DotSepBuildIdents := ⟨[(BuildIdent.digits (⟨⟨"0", rfl⟩, rfl⟩: Digits))], rfl⟩

namespace DotSepBuildIdents

/--
Returns a string representation of dot-separated build identifiers.
-/
def toString : DotSepBuildIdents → String := NonEmptyList.toDotSeparatedString

instance : ToString DotSepBuildIdents := ⟨toString⟩

/--
Parses the given string slice and if it is a valid dot-separated build identifiers,
returns it wrapped in a `ParserResult`.
-/
def parse (s : String.Slice) : ParserResult DotSepBuildIdents :=
  NonEmptyList.parse BuildIdent s  '.'

instance : Parser DotSepBuildIdents := ⟨parse⟩

end DotSepBuildIdents

end BuildIdentifiers

section PreReleaseIdentifiers

/--
Defines the type for pre-release identifiers in accordance with
```text
  <pre-release identifier> ::= <alphanumeric identifier>
                            | <numeric identifier>
```
(see https://semver.org/#backusnaur-form-grammar-for-valid-semver-versions).
-/
inductive PreRelIdent where
  | alphanumIdent (val : AlphanumIdent) : PreRelIdent
  | numIdent (val : NumIdent) : PreRelIdent

deriving instance DecidableEq, BEq, Repr for PreRelIdent

namespace PreRelIdent

/--
_Less-than_-relation for pre-release identifiers. Numeric identifiers
always have lower precedence than alphanumeric (non-numeric)
identifiers (see https://semver.org/, section 11.4.3).
-/
def lt (a b : PreRelIdent) : Prop :=
  match a, b with
  | alphanumIdent _, numIdent _ => False
  | numIdent _, alphanumIdent _ => True
  | alphanumIdent s, alphanumIdent t
  | numIdent s, numIdent t => s < t

instance : LT PreRelIdent := ⟨lt⟩

/--
Decidable _less-than_ for `PreRelIdent`.
-/
def decLt (a b : PreRelIdent) : Decidable (a < b) :=
  match ha: a, hb: b with
  | alphanumIdent s, alphanumIdent t
  | numIdent s, numIdent t =>
      if h: s < t then isTrue h else isFalse h
  | alphanumIdent _, numIdent _ =>
      have h : ¬ a.lt b := by unfold lt; simp [ha, hb]
      isFalse (by rw [ha, hb] at h; exact h)
  | numIdent _, alphanumIdent _ =>
      have h : a.lt b := by unfold lt; simp [ha, hb]
      isTrue (by rw [ha, hb] at h; exact h)

instance : DecidableLT PreRelIdent := decLt

/--
Returns the string representation of a pre-release identifier.
-/
def toString : PreRelIdent → String
  | alphanumIdent val => (ToString.toString val)
  | numIdent val => (ToString.toString val)

instance : ToString PreRelIdent := ⟨toString⟩

/--
Parses the given string slice and if it is a valid pre-release identifier, returns
it wrapped in a `ParserResult`.
-/
def parse (s : String.Slice) : ParserResult PreRelIdent  :=
  match AlphanumIdent.parse s  with
  | .success val => .success (alphanumIdent val)
  | .failure e1 =>
    match NumIdent.parse s with
    | .success val => .success (numIdent val)
    | .failure e2 => .failure {
        message := s!"neither alphanumeric nor numeric identifier found because \n1. {e1.message} or\n2. {e2.message}"
        input := s
      }

instance : Parser PreRelIdent := ⟨parse⟩

end PreRelIdent

/--
Defines dot-separated pre-release identifiers in accordance with
```text
  <dot-separated pre-release identifiers> ::= <pre-release identifier>
                                        | <pre-release identifier> "." <dot-separated pre-release identifiers>
```
(see https://semver.org/#backusnaur-form-grammar-for-valid-semver-versions).
-/
def DotSepPreRelIdents : Type := NonEmptyList PreRelIdent

deriving instance DecidableEq, BEq, Repr for DotSepPreRelIdents
instance : Inhabited DotSepPreRelIdents := ⟨[(PreRelIdent.numIdent ⟨⟨⟨"0", rfl⟩, rfl⟩, rfl⟩)], rfl⟩

namespace DotSepPreRelIdents

/--
Provides a representation for dot-separated pre-release identifiers
so that `#eval` can be used.
-/
def repr (a : DotSepPreRelIdents) (n: Nat) : Std.Format :=
  List.repr a.val n

instance : Repr DotSepPreRelIdents := ⟨repr⟩

def lt (a b : DotSepPreRelIdents) : Prop := NonEmptyList.lt a b
instance : LT DotSepPreRelIdents := ⟨lt⟩

/--
Decidable _less-than_-relation for `DotSepPreRelIdents`.
-/
def decLt (a b : DotSepPreRelIdents) : Decidable (a < b) := NonEmptyList.decLt a b

instance : DecidableLT DotSepPreRelIdents := decLt

def toString : DotSepPreRelIdents → String := NonEmptyList.toDotSeparatedString

instance : ToString DotSepPreRelIdents := ⟨toString⟩

/--
Parses the given string slice and if it is a valid dot-separated pre-release
identifiers, returns it wrapped in a `ParserResult`.
-/
def parse (s : String.Slice) : ParserResult DotSepPreRelIdents  :=
  NonEmptyList.parse PreRelIdent s '.'

instance : Parser DotSepPreRelIdents := ⟨parse⟩

end DotSepPreRelIdents

end PreReleaseIdentifiers

section VersionCores

/--
Defines the version _core_ in accordance with
```text
  <version core> ::= <major> "." <minor> "." <patch>
  <major> ::= <numeric identifier>
  <minor> ::= <numeric identifier>
  <patch> ::= <numeric identifier>
```
(see https://semver.org/#backusnaur-form-grammar-for-valid-semver-versions).

Version cores default to `1.0.0`.
-/
structure VersionCore where
  major : Nat := 1
  minor : Nat := 0
  patch : Nat := 0
deriving DecidableEq, BEq, Repr, Inhabited

namespace VersionCore

/--
Returns the string representation of a version core.
-/
def toString (a : VersionCore) : String := s!"{a.major}.{a.minor}.{a.patch}"

instance : ToString VersionCore := ⟨toString⟩

/--
Returns the version core as list of three natural numbers.
-/
def toList (v : VersionCore) : List Nat := [v.major, v.minor, v.patch]

/--
Constructs a version core from a list of three natural numbers.
-/
def fromList (l : List Nat) (h : l.length == 3) : VersionCore :=
  match l with
  | [m,n,p] => {major := m, minor := n, patch := p}

/--
_Less-than_-relation for version cores.
-/
def lt (v w : VersionCore) : Prop := v.toList < w.toList
instance : LT VersionCore := ⟨lt⟩

/--
Decides if `<` holds true for two version cores.
-/
def decLt (v w : VersionCore) : Decidable (v < w) := v.toList.decidableLT w.toList
instance : DecidableLT VersionCore := decLt

/--
Parses the given string and if it is a valid version core, returns it
wrapped in a `ParserResult`.
-/
def parse (s : String.Slice) : ParserResult VersionCore  :=
  match NonEmptyList.parse NumIdent s '.' with
  | .success l =>
      let nums := l.val.map NumIdent.toNat
      if h : nums.length == 3 then
        .success (fromList nums h)
      else
        .failure {
          message := "exactly three numbers - separated by '.' - must be provided, not one more, not one less",
          input := s
        }
  | .failure e => .failure e

instance : Parser VersionCore := ⟨parse⟩

end VersionCore
end VersionCores

section Versions

/--
Defines a full semantic version in accordance with
```text
  <version> ::= <version core>
              | <version core> "-" <pre-release>
              | <version core> "+" <build>
              | <version core> "-" <pre-release> "+" <build>
  <pre-release> ::= <dot-separated pre-release identifiers>
  <build> ::= <dot-separated build identifiers>
```
(see https://semver.org/#backusnaur-form-grammar-for-valid-semver-versions).
-/
structure Version extends VersionCore where
  preRelease  : Option DotSepPreRelIdents := none
  build       : Option DotSepBuildIdents := none
deriving DecidableEq, BEq, Repr, Inhabited

namespace Version

/--
Returns the string representation of a version.
-/
def toString (a : Version) : String :=
  match a.preRelease, a.build with
  | none, none => s!"{a.toVersionCore}"
  | some r, none => s!"{a.toVersionCore}-{r}"
  | none, some b => s!"{a.toVersionCore}+{b}"
  | some r, some b => s!"{a.toVersionCore}-{r}+{b}"

instance : ToString Version := ⟨toString⟩

/--
Helper function for comparing the parts of versions
outside the version core.
-/
def ltPreRelease (a b : Version) : Bool :=
  match a.preRelease, b.preRelease with
  | some _, none => true
  | some s, some t => (s.decLt t).decide
  | none, none | none, some _ => false

/--
_Less-than_-relation for versions in accordance with
[section 11 of the SemVer specification](https://semver.org/#spec-item-11).
-/
def lt (v w : Version) : Prop :=
  (v.toVersionCore < w.toVersionCore) ∨
  (v.toVersionCore = w.toVersionCore ∧ (v.ltPreRelease w = true))

instance : LT Version := ⟨lt⟩

/--
Decides if `<` holds true for two versions.
-/
def decLt (v w : Version) : Decidable (v < w) :=
  match v.toVersionCore.decLt w.toVersionCore with
  | .isTrue h1 =>
    have : v.lt w := by unfold lt; simp [h1]
    .isTrue this
  | .isFalse h1 =>
    if h2 : v.toVersionCore = w.toVersionCore then
      if h3: v.ltPreRelease w then
        have : lt v w := by unfold lt; simp [h2, h3]
        .isTrue this
      else
        have : ¬ lt v w := by unfold lt; simp [h1]; simp[h2, h3]
        .isFalse this
    else
       have this : ¬ lt v w := by unfold lt; simp [h1, h2]
       .isFalse this

instance : DecidableLT Version := decLt

/--
Helper function that parses the version core and optional
pre-release-part of a version string slice.
-/
def parseCorePreRel (s : String.Slice) :
  ParserResult (VersionCore × Option DotSepPreRelIdents) :=
  let minus_pos := s.find (· == '-')
  let core_res := VersionCore.parse (s.sliceTo minus_pos)
  match core_res with
  | .failure e => .failure e
  | .success core =>
    if g : minus_pos = s.endPos then
      .success (core, none)
    else
      let pre_rel_slice := s.sliceFrom (minus_pos.next g)
      match DotSepPreRelIdents.parse pre_rel_slice with
      | .success pre_rel => .success (core, pre_rel)
      | .failure e =>
        .failure {
          message := e.message,
          input := pre_rel_slice
        }

/--
Parses the given string slice and if it is a valid version, returns it
wrapped in a `ParserResult`.
-/
def parse (s : String.Slice) : ParserResult Version :=
  let plus_pos := s.find (· == '+')
  let core_pre_rel_slice := s.sliceTo plus_pos
  match parseCorePreRel core_pre_rel_slice with
  | .failure e => .failure e
  | .success core_pre_rel_res =>
    if g : plus_pos = s.endPos then -- no '+' found
      .success {
        toVersionCore := core_pre_rel_res.fst,
        preRelease := core_pre_rel_res.snd,
        build := none
      }
    else -- '+' found
      let build_slice := s.sliceFrom (plus_pos.next g)
      match DotSepBuildIdents.parse build_slice with
      | .success build_res =>
        .success {
          toVersionCore := core_pre_rel_res.fst,
          preRelease := core_pre_rel_res.snd,
          build := build_res
        }
      | .failure e =>
        .failure {
          message := e.message,
          input := build_slice
        }

instance : Parser Version := ⟨parse⟩

/--
Returns `true` if public API provided under this version is stable.
-/
def isStable (v: Version) : Bool :=
  match v with
  | { major := 0, minor := _, patch := _, preRelease := _, build := _ }
  | { major := _, minor := _, patch := _, preRelease := some _, build := _ } => false
  | _ => true

/--
Returns a version that is the next major version based on the provided version.
The returned version has no pre-release or build metadata.
-/
def nextMajor (v : Version) : Version := {major := v.major + 1}

/--
Returns a version that is the next minor version based on the provided version.
The returned version has no pre-release or build metadata.
-/
def nextMinor (v : Version) : Version := {major := v.major, minor := v.minor + 1}

/--
Returns a version that is the next patch version based on the provided version.
The returned version has no pre-release or build metadata.
-/
def nextPatch (v : Version) : Version := {major := v.major, minor := v.minor, patch := v.patch + 1}

/--
Returns a version that is the subsequent pre-release version based
on the provided version and pre-release string.

If the resulting version is not greater than the provided version, or if
the pre-release string is invalid, `none` is returned.
-/
def subsequentPreRelease? (v : Version) (str : String) : Option Version :=
  match parse s!"{v.toVersionCore}-{str}" with
  | .success w => if v < w then w else none
  | .failure _ => none

/--
Returns a version that is the same as the provided version but with
the pre-release part set to the provided string.

If the resulting version is not greater than the provided version, or if
the pre-release string is invalid, `none` is returned.
-/
def setPreRelease? (v: Version) (str : String) : Option Version :=
  match v with
  | { toVersionCore := c, preRelease := _ , build := _ } =>
    (parse s!"{c}-{str}").to?

/--
Returns a version that is the same as the provided version but with
the build part set to the provided string.

If the given string is not valid as build metadata, `none` is returned.
-/
def setBuild? (v: Version) (str : String) : Option Version :=
  match v with
  | { toVersionCore := c, preRelease := none, build := _ } =>
    (parse s!"{c}+{str}").to?
  | { toVersionCore := c, preRelease := some p, build := _ } =>
    (parse s!"{c}-{p}+{str}").to?

/--
Helper function that checks if a character can be the start of a version
in a string, given the previous character (if any).
-/
def isPossibleStart (previous : Option Char) (current : Char) : Bool :=
  match previous, current with
  | none, d => d.isDigit
  | some c, d => (!c.isDigit) && (d.isDigit)

end Version

/--
Helper function that checks if a character is valid in a version string.
-/
def Char.isValidForVersion (c : Char ) : Bool := c.isAllowedForIdentifier || c == '.' || c == '+'

def VersionCore.addPreRelease? (c : VersionCore) (suffix : String) : Option Version :=
  (Version.parse s!"{c}-{suffix}").to?

end Versions

section Extraction

def cutOffPrefix (s: String.Slice) : String.Slice := s.dropWhile (fun c => !c.isDigit')

/--
Extracts all versions that are contained in a given string.
-/
def extractVersions (str: String) : List Version :=
  mapParser (str.split (not ∘ Char.isValidForVersion)).toList
  where mapParser : List String.Slice → List Version
  | [] => []
  | text::tail =>
    match Version.parse (cutOffPrefix text) with
    | .success v => v::(mapParser tail) -- append
    | .failure _ => mapParser tail -- ignore

end Extraction

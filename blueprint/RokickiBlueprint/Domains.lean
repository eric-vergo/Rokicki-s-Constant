/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
-/
import PILean
import PILean.Trust.Attr

/-! # Half-planes in the bounded-sums argument -/

open PILean PILean.Diagram

/-- The real parts in the three open half-planes used in the continuation argument.
The three rows share a horizontal scale. -/
@[figure illustration]
def Pictures.domains : Diagram where
  title := "Real parts in the continuation argument"
  description := "Each ray excludes its left endpoint and extends to the right."
  width := 360
  narrowWidth := some 280
  marks := [
    { part := .note 0, shape := .text "$A$" (0, 100) .center },
    { part := .note 1, shape := .circle (80, 100) 5 },
    { part := .note 2, shape := .arrow (85, 100) (300, 100) },
    { part := .note 3, shape := .text "0" (80, 79) .center },
    { part := .note 4, shape := .text "$A$ and $H$" (0, 50) .center },
    { part := .note 5, shape := .circle (150, 50) 5 },
    { part := .note 6, shape := .arrow (155, 50) (300, 50) },
    { part := .note 7, shape := .text "1/2" (150, 29) .center },
    { part := .note 8, shape := .text "Product" (0, 0) .center },
    { part := .note 9, shape := .circle (220, 0) 5 },
    { part := .note 10, shape := .arrow (225, 0) (300, 0) },
    { part := .note 11, shape := .text "1" (220, -21) .center }]

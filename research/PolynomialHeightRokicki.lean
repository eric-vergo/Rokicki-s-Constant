/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PolynomialHeightWitness

/-! # Finite polynomial-height exclusions for the original prime constant -/

namespace RokickiConstant.Height

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def multipliers2 : List ℕ :=
  heightMultipliers% (include_str "certificates/polynomial-height/degree-02.json")

/-- No integer polynomial of degree at most 2 and height at most `10 ^ 1232`,
other than zero, vanishes at the original prime constant. -/
theorem excludesHeight_degree2 : ExcludesHeight Real.rokickiConstant 2 (10 ^ 1232) :=
  excludesHeight_of_prime_witness 2 _ multipliers2
    [5, 4, 7] (by decide +kernel) (by decide +kernel)

#print axioms excludesHeight_degree2

private def multipliers3 : List ℕ :=
  heightMultipliers% (include_str "certificates/polynomial-height/degree-03.json")

/-- No integer polynomial of degree at most 3 and height at most `10 ^ 924`,
other than zero, vanishes at the original prime constant. -/
theorem excludesHeight_degree3 : ExcludesHeight Real.rokickiConstant 3 (10 ^ 924) :=
  excludesHeight_of_prime_witness 3 _ multipliers3
    [6, 4, 7, 12] (by decide +kernel) (by decide +kernel)

#print axioms excludesHeight_degree3

private def multipliers4 : List ℕ :=
  heightMultipliers% (include_str "certificates/polynomial-height/degree-04.json")

/-- No integer polynomial of degree at most 4 and height at most `10 ^ 738`,
other than zero, vanishes at the original prime constant. -/
theorem excludesHeight_degree4 : ExcludesHeight Real.rokickiConstant 4 (10 ^ 738) :=
  excludesHeight_of_prime_witness 4 _ multipliers4
    [6, 4, 3, 28, 9] (by decide +kernel) (by decide +kernel)

#print axioms excludesHeight_degree4

private def multipliers5 : List ℕ :=
  heightMultipliers% (include_str "certificates/polynomial-height/degree-05.json")

/-- No integer polynomial of degree at most 5 and height at most `10 ^ 615`,
other than zero, vanishes at the original prime constant. -/
theorem excludesHeight_degree5 : ExcludesHeight Real.rokickiConstant 5 (10 ^ 615) :=
  excludesHeight_of_prime_witness 5 _ multipliers5
    [23, 57, 38, 37, 9, 16] (by decide +kernel) (by decide +kernel)

#print axioms excludesHeight_degree5

private def multipliers6 : List ℕ :=
  heightMultipliers% (include_str "certificates/polynomial-height/degree-06.json")

/-- No integer polynomial of degree at most 6 and height at most `10 ^ 527`,
other than zero, vanishes at the original prime constant. -/
theorem excludesHeight_degree6 : ExcludesHeight Real.rokickiConstant 6 (10 ^ 527) :=
  excludesHeight_of_prime_witness 6 _ multipliers6
    [126, 76, 21, 22, 120, 68, 32] (by decide +kernel) (by decide +kernel)

#print axioms excludesHeight_degree6

private def multipliers7 : List ℕ :=
  heightMultipliers% (include_str "certificates/polynomial-height/degree-07.json")

/-- No integer polynomial of degree at most 7 and height at most `10 ^ 461`,
other than zero, vanishes at the original prime constant. -/
theorem excludesHeight_degree7 : ExcludesHeight Real.rokickiConstant 7 (10 ^ 461) :=
  excludesHeight_of_prime_witness 7 _ multipliers7
    [89, 102, 213, 235, 106, 255, 73, 134] (by decide +kernel) (by decide +kernel)

#print axioms excludesHeight_degree7

private def multipliers8 : List ℕ :=
  heightMultipliers% (include_str "certificates/polynomial-height/degree-08.json")

/-- No integer polynomial of degree at most 8 and height at most `10 ^ 409`,
other than zero, vanishes at the original prime constant. -/
theorem excludesHeight_degree8 : ExcludesHeight Real.rokickiConstant 8 (10 ^ 409) :=
  excludesHeight_of_prime_witness 8 _ multipliers8
    [82, 131, 73, 197, 284, 220, 193, 159, 168] (by decide +kernel) (by decide +kernel)

#print axioms excludesHeight_degree8

private def multipliers9 : List ℕ :=
  heightMultipliers% (include_str "certificates/polynomial-height/degree-09.json")

/-- No integer polynomial of degree at most 9 and height at most `10 ^ 368`,
other than zero, vanishes at the original prime constant. -/
theorem excludesHeight_degree9 : ExcludesHeight Real.rokickiConstant 9 (10 ^ 368) :=
  excludesHeight_of_prime_witness 9 _ multipliers9
    [257, 398, 550, 723, 363, 158, 548, 38, 286, 35] (by decide +kernel) (by decide +kernel)

#print axioms excludesHeight_degree9

private def multipliers10 : List ℕ :=
  heightMultipliers% (include_str "certificates/polynomial-height/degree-10.json")

/-- No integer polynomial of degree at most 10 and height at most `10 ^ 335`,
other than zero, vanishes at the original prime constant. -/
theorem excludesHeight_degree10 : ExcludesHeight Real.rokickiConstant 10 (10 ^ 335) :=
  excludesHeight_of_prime_witness 10 _ multipliers10
    [1919, 378, 1954, 1271, 92, 1665, 329, 1291, 762, 1520, 306] (by decide +kernel) (by decide +kernel)

#print axioms excludesHeight_degree10

private def multipliers11 : List ℕ :=
  heightMultipliers% (include_str "certificates/polynomial-height/degree-11.json")

/-- No integer polynomial of degree at most 11 and height at most `10 ^ 307`,
other than zero, vanishes at the original prime constant. -/
theorem excludesHeight_degree11 : ExcludesHeight Real.rokickiConstant 11 (10 ^ 307) :=
  excludesHeight_of_prime_witness 11 _ multipliers11
    [748, 105, 2800, 3100, 3004, 1252, 2527, 3677, 3255, 182, 3953, 1208] (by decide +kernel) (by decide +kernel)

#print axioms excludesHeight_degree11

private def multipliers12 : List ℕ :=
  heightMultipliers% (include_str "certificates/polynomial-height/degree-12.json")

/-- No integer polynomial of degree at most 12 and height at most `10 ^ 283`,
other than zero, vanishes at the original prime constant. -/
theorem excludesHeight_degree12 : ExcludesHeight Real.rokickiConstant 12 (10 ^ 283) :=
  excludesHeight_of_prime_witness 12 _ multipliers12
    [5976, 5489, 3546, 403, 7842, 1867, 4725, 1684, 688, 2293, 7788, 6363, 3642] (by decide +kernel) (by decide +kernel)

#print axioms excludesHeight_degree12

end RokickiConstant.Height

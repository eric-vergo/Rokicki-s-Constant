/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchAffineTransfer
import research.PrimeSwitchAffinePrefix

/-! # Unconditional directed switch bounds for rational affine images -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template

theorem chargeLaw_proof : chargeLaw :=
  chargeLaw_of_buffer (bufferLaw_of_floor floorLaw_proof)

theorem relationLaw_proof : relationLaw :=
  relationLaw_of_shell shellLaw_proof chargeLaw_proof

theorem affineLaw_proof : affineLaw :=
  affineLaw_of_relation relationLaw_proof orbitLaw_proof

theorem affinePrefixLaw_proof : affinePrefixLaw :=
  affinePrefixLaw_of_affine affineLaw_proof

#print count
#print relation
#print chargeLaw
#print relationLaw
#print affineLaw
#print affinePrefixLaw

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.chargeLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.relationLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.affineLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.affinePrefixLaw_proof

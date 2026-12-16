/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
-/
import PILeanVerso
import RokickiBlueprint.Domains

/-! # Figure metadata for the blueprint generator -/

/-- Import this table so its module initializer registers the source metadata before
the interpreted generator runs. -/
def Pictures.table : PILeanVerso.SiteFigures := site_figures%

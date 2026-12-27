/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, GPT-6.3 Astra (OpenAI), Claude (Anthropic)
-/
import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import RokickiBlueprint.Introduction
import RokickiBlueprint.RokickiConstant
import RokickiBlueprint.BinaryExpansion
import RokickiBlueprint.PartialSums
import RokickiBlueprint.EulerProduct
import RokickiBlueprint.CharacterSums
import RokickiBlueprint.MainTheorem
import RokickiBlueprint.PrimeNumberTheorem
import RokickiBlueprint.ThirdParty

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Rokicki's constant is irrational" =>

%%%
authors := ["Eric Vergo", "GPT-6.3 Astra (OpenAI)", "Claude (Anthropic)"]
%%%

{include 0 RokickiBlueprint.Introduction}
{include 0 RokickiBlueprint.RokickiConstant}
{include 0 RokickiBlueprint.BinaryExpansion}
{include 0 RokickiBlueprint.PartialSums}
{include 0 RokickiBlueprint.EulerProduct}
{include 0 RokickiBlueprint.CharacterSums}
{include 0 RokickiBlueprint.MainTheorem}
{include 0 RokickiBlueprint.PrimeNumberTheorem}

{blueprint_graph}

{blueprint_summary}

{include 0 RokickiBlueprint.ThirdParty}

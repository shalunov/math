module
public import Steiner.F11
public import Steiner.F19
public import Steiner.Eliminate
public import Mathlib.Tactic.ComputeDegree

@[expose] public section

namespace Steiner.Arithmetic
open Polynomial Elim

lemma identity11 {R : Type*} [CommRing R] (hp : (11:R) = 0) (x : R) :
    octic x = 10 * f11 x := by
  unfold octic f11
  linear_combination (25288961615123547325090909090*x^8
       + 13698891027105603097693090910*x^7
       + 26225208373945061504336989090*x^6
       + 11205259943867892802638196360*x^5
       + 8902496995465705826658676360*x^4
       + 2061743320368565708777658180*x^3
       - 2450208430752137635921920000*x^2
       - 371499723414504464235054550*x
       + 159459320060307282627490910) * hp

lemma identity19 {R : Type*} [CommRing R] (hp : (19:R) = 0) (x : R) :
    octic x = 7*x*(x^2+5*x+8)*f19 x := by
  unfold octic f19
  linear_combination (14640977777176790556631578947*x^8
       + 7930936910429559688138105258*x^7
       + 15183015374389246134089835767*x^6
       + 6487255756976148464685271541*x^5
       + 5154077207901198110170812622*x^4
       + 1193640869687064357713381067*x^3
       - 1418541723067027052375848438*x^2
       - 215078787239976268767663152*x
       + 92318553719125268889600000) * hp

lemma char11 {K : Type*} [CommRing K] [Algebra (ZMod 11) K] : (11:K) = 0 := by
  simpa [map_ofNat] using congrArg (algebraMap (ZMod 11) K) (show (11:ZMod 11) = 0 by decide)

lemma char19 {K : Type*} [CommRing K] [Algebra (ZMod 19) K] : (19:K) = 0 := by
  simpa [map_ofNat] using congrArg (algebraMap (ZMod 19) K) (show (19:ZMod 19) = 0 by decide)

theorem noOcticRoot (K : Type) [Field K] [Algebra (ZMod 11) K] [Fintype K]
    (m : ℕ) (hpos : 0 < m) (hle : m ≤ 4) (hc : Fintype.card K = 11^m) (x : K) :
    octic x ≠ 0 := by
  intro ho
  have hp : (11:K) = 0 := char11
  rw [identity11 hp] at ho
  have hn : (10:K) ≠ 0 := by
    intro h
    apply one_ne_zero (α:=K)
    linear_combination hp - h
  have hf := (mul_eq_zero.mp ho).resolve_left hn
  have h := FiniteField.pow_card x
  rw [hc] at h
  rcases show m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega with rfl | rfl | rfl | rfl
  · exact exclude11_1 x hf hp h
  · exact exclude11_2 x hf hp h
  · exact exclude11_3 x hf hp h
  exact exclude11_4 x hf hp h

noncomputable def quintic : (ZMod 19)[X] := f19 X

lemma quintic_deg : quintic.natDegree = 5 := by
  unfold quintic f19
  compute_degree!

lemma quintic_monic : quintic.Monic := by
  unfold quintic f19
  monicity!

theorem quintic_irred : Irreducible quintic := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  apply smallFields quintic_monic (by rw [quintic_deg]; decide)
  intro K _ _ _ m hpos hle hc x hf
  rw [quintic_deg] at hle
  have hp : (19:K) = 0 := char19
  have he : f19 x = 0 := by simpa [quintic,f19,map_ofNat] using hf
  have h := FiniteField.pow_card x
  rw [hc] at h
  rcases show m = 1 ∨ m = 2 by omega with rfl|rfl
  · exact exclude19_1 x he hp h
  exact exclude19_2 x he hp h

end Steiner.Arithmetic

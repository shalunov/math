module
public import IU156GroupBoundary
public import IU156SplitLower
public import IU156Rational
public import IU156Two

/-! Corollary 15.6.3. The three finite kinds of seed, the alternating
example of exponent three, and the rational split restriction. -/
@[expose] public section
open scoped Cardinal Classical commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Small
noncomputable section
variable {c d : Cardinal.{u}}

theorem Lower.mono {P Q : ∀ G : Type u, [Group G] → Prop} (h : Lower c d P)
    (hPQ : ∀ (G : Type u) [Group G], P G → Q G) : Lower c d Q :=
  fun I Y _ hY hc => h I Y hY (fun G _ hs hp => hc G hs (hPQ G hp))

open Cube.Element in
theorem exponent_three (hc : c.IsRegular) (huc : ℵ₀ < c) (hb : HypothesisB c d) :
    ExLower c d 3 := by
  obtain ⟨hd,hdc,hlarge,⟨L⟩⟩ := hb
  intro I Y _ hY hCover
  apply lower_from_patterns hc huc hd hdc hlarge L (fun i => Fin 13 → Y i)
    (fun _ => phi) (fun _ => psi)
    (fun i => interval_finite_tuple_card hc.1 (hY i) 13) (fun i => exclusion (Y i))
  intro f
  have hk : Cardinal.mk F3.{u} ≤ c := Cardinal.mk_le_aleph0.trans hc.1
  have : Infinite (IntervalOrdinal c) :=
    Cardinal.infinite_iff.mpr (hc.1.trans_eq (Cardinal.mk_ord_toType c).symm)
  obtain ⟨x,y,z,hne⟩ := nonzero_triple f F3.{u} (Classical.arbitrary _)
  have h3 : Three (Cube.Element F3.{u} f) := ⟨fourfold_mathlib,x,y,z,hne⟩
  have hex : Exact 3 (Cube.Element F3.{u} f) :=
    ⟨power_three,⁅⁅x,y⁆,z⁆,orderOf_eq_prime (power_three _) hne⟩
  obtain ⟨i,m,hm⟩ := hCover _ (group_card hc.1 hk f) ⟨h3,hex⟩
  exact ⟨i,_,intervalRealizes_map (fun x => m ∘ x)
    (phi_map m) (psi_map m hm) (realize f F3.{u})⟩

theorem countable_bound (K : Type) [Countable K] (hc : ℵ₀ ≤ c) :
    Cardinal.lift.{u} (Cardinal.mk K) ≤ c :=
  (Cardinal.lift_le.mpr Cardinal.mk_le_aleph0).trans (Cardinal.lift_aleph0.trans_le hc)

theorem exponent_four (hc : c.IsRegular) (huc : ℵ₀ < c) (hb : HypothesisB c d) :
    Lower c d (fun G _ => Three G ∧ Exact 4 G ∧ InPower Two.Seed.{u} G ∧ SplitsTwo G) := by
  have h := split_lower Two.φ hc huc hb (countable_bound Two.K hc.1)
    (Cardinal.mk_le_aleph0.trans hc.1) (Cardinal.mk_le_aleph0.trans hc.1)
    Two.hlin Two.three Two.fails Two.exact4
  exact h.mono fun _ _ ha => ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.2 Two.elemM Two.elemV⟩

theorem trunc_three (K : Type) [Field K] [NeZero (2 : K)] :
    Three (Truncated.Seed.{u} K) := by
  obtain ⟨q,w,hw⟩ := Truncated.fails.{u} K
  exact ⟨Truncated.class_le K,q,w,w,hw⟩

theorem odd_power (hc : c.IsRegular) (huc : ℵ₀ < c) (hb : HypothesisB c d)
    (p : ℕ) [Fact p.Prime] [NeZero (2 : ZMod p)] {m : ℕ}
    (hm : Exact m (Truncated.Seed.{u} (ZMod p))) :
    Lower c d (fun G _ => Three G ∧ Exact m G ∧
      InPower (Truncated.Seed.{u} (ZMod p)) G ∧ Splits G) := by
  have h := split_lower (Truncated.φ (ZMod p)) hc huc hb (countable_bound (ZMod p) hc.1)
    (Cardinal.mk_le_aleph0.trans hc.1) (Cardinal.mk_le_aleph0.trans hc.1)
    (Truncated.linear _) (trunc_three _) (Truncated.fails _) hm
  exact h.mono fun _ _ ha => ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1⟩

theorem Roots.torsion_free {G : Type u} [Group G] (h : Roots G) : TorsionFree G :=
  fun n hn _ hx => (h n hn 1).unique hx (one_pow n)

theorem rational (hc : c.IsRegular) (huc : ℵ₀ < c) (hb : HypothesisB c d) :
    Lower c d (fun G _ => Three G ∧ Splits G ∧ Roots G ∧ TorsionFree G) := by
  apply split_lower_of_restrictions (Truncated.φ ℚ) hc huc hb (countable_bound ℚ hc.1)
    (Cardinal.mk_le_aleph0.trans hc.1) (Cardinal.mk_le_aleph0.trans hc.1)
    (Truncated.linear _) (trunc_three _) (Truncated.fails _)
  intro X T U hi A ha hs _ _
  have hr := Truncated.restricted_roots T U hi
  exact ⟨ha,hs,hr,hr.torsion_free⟩

#print axioms exponent_three
#print axioms exponent_four
#print axioms odd_power
#print axioms rational
end
end IU.Root.Ch17.JointGroups.Boundary.Small

module
public import IU156GroupHostCore
public import IU156GroupLaws
public import IU156Sharp
public import JointGroupsTablesTensorsGroupsExact

/-! Theorem 15.6.1, positive group implication, printed p. 297. -/
@[expose] public section
open scoped Cardinal commutatorElement Classical
universe u
namespace IU.Root.Ch17.JointGroups.Boundary
open IU.Root.Packing
noncomputable section

variable {c : Cardinal.{u}}
namespace GroupHost

/-- A single square table gives a single receiving integral rectangle by
Theorem 15.1.1. Restrict each of its three sorts to n-torsion. -/
theorem receiver (hc : ℵ₀ ≤ c) (h : HypothesisA c) (n : ℕ) :
    ∃ H : BoundedTensorCode c n, ∀ A : BoundedTensorCode c n, BoundedTensorReceives A H := by
  obtain ⟨hp,F,hF⟩ := h
  have hfixed : ArrayCover 2 c c (Slot c) 1 :=
    ⟨{F},(Cardinal.mk_singleton F).le,fun A => ⟨F,rfl,hF A⟩⟩
  have hweak : WeakArrayNumber 2 c c ≤ 1 :=
    csInf_le (OrderBot.bddBelow _) (fixed_array_to_weak le_rfl hfixed)
  have hnum : MultiTensorNumber 2 c c ≤ 1 :=
    (multiTensor_weak_eq (by decide : 0 < 2) hc le_rfl hp).trans_le hweak
  obtain ⟨S,hS,hcov⟩ := bounded_rect_cover_of_integral n (integralRect_cover_min hc le_rfl)
  have hs := Cardinal.mk_le_one_iff_set_subsingleton.mp (hS.trans hnum)
  -- The zero table shows that the covering family is inhabited.
  let U := killedBy (SmallDivisible c) n
  have hk (x : U) : n • x = 0 := Subtype.ext (mem_killedBy.mp x.property)
  have hu : Cardinal.mk U ≤ c := (Cardinal.mk_subtype_le _).trans_eq (smallDivisible_card hc)
  let A₀ := normalTensor hk hk hk hu hu hu (0 : U →+ U →+ U)
  obtain ⟨H,hH,_⟩ := hcov A₀
  refine ⟨H,fun A => ?_⟩
  obtain ⟨T,hT,hAT⟩ := hcov A
  exact (hs hT hH) ▸ hAT

theorem joint (hc : ℵ₀ ≤ c) (h : HypothesisA c) (m n : ℕ)
    (hm : n ∣ m) (hbin : n ∣ m.choose 2) : Universal c m n := by
  by_cases ha : n = 1
  · subst n
    exact abelian hc m
  by_cases hn : n = 0
  · subst n
    have e : m = 0 := zero_dvd_iff.mp hm
    subst m
    obtain ⟨H,hH⟩ := receiver hc h 0
    exact unrestricted hc H hH
  obtain ⟨H,hH⟩ := receiver hc h n
  by_cases hzero : m = 0
  · subst m
    exact derived hc (Nat.pos_of_ne_zero hn) H hH
  exact bounded hc (Nat.pos_of_ne_zero hn) hm hbin H hH

end GroupHost

def GroupLaw (E : Set (GroupWord × GroupWord)) : Prop :=
  ∀ (G : Type u) [Group G], GroupModels E G → ∀ x y z : G, ⁅⁅x,y⁆,z⁆ = 1

/-- Theorem 15.6.1, positive group implication for every variety in the
full group language. An internal host for the original equations. -/
theorem group_positive (E : Set (GroupWord × GroupWord)) (hc : ℵ₀ ≤ c)
    (hlaw : GroupLaw.{u} E) (h : HypothesisA c) :
    ∃ (H : Type u) (_ : Group H), Cardinal.mk H ≤ c ∧ GroupModels E H ∧
      ∀ (G : Type u) [Group G], Cardinal.mk G ≤ c → GroupModels E G →
        ∃ e : G →* H, Function.Injective e := by
  obtain ⟨H,inst,hH,hm,hcov⟩ := GroupHost.joint hc h (GroupLaws.m E) (GroupLaws.n E)
    (GroupLaws.n_dvd_m E) (GroupLaws.n_dvd_choose E)
  exact ⟨H,inst,hH,(GroupLaws.variety_iff E hlaw).mpr hm,
    fun G _ hG hE => hcov G hG ((GroupLaws.variety_iff E hlaw).mp hE)⟩

#print axioms GroupHost.receiver
#print axioms GroupHost.joint
#print axioms group_positive
end
end IU.Root.Ch17.JointGroups.Boundary

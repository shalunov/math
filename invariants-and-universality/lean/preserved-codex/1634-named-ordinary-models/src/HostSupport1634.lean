import TwoReadings1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t F T E X W : ZFSet.{u}} {P : Plain M a b c}
    {G : Set P.full.Conditions}

def BinaryRep (N b a E X : ZFSet.{u}) :=
  ∃ f ∈ N, ∃ g ∈ N, IsFunc b b f ∧ IsFunc a b g ∧
    ∀ i ∈ b, ∀ j ∈ a, ∀ u v, pair i u ∈ f → pair j v ∈ g →
      (pair i j ∈ X ↔ pair u v ∈ E)

def NoBinaryHost (N b a : ZFSet.{u}) :=
    ∀ E ∈ N, ∃ X ∈ N, X ⊆ prod b a ∧ ¬ BinaryRep N b a E X

structure HostPlan (P : Plain M a b c) (G : Set P.full.Conditions) (E F T : ZFSet.{u}) : Prop where
  rows : F ∈ M
  indexed : Injects b c F
  tests : T ∈ M
  read : ∀ u ∈ b, ∀ v ∈ b, pair u v ∈ E ↔ ∃ q ∈ G, pair (pair u v) q.val ∈ T
  avoids : ∀ i x, pair i x ∈ F → ∀ u v, ∀ q : P.full.Conditions, pair (pair u v) q.val ∈ T →
    ¬ Occupied M q.val x

include B in
theorem host_plan (v : Levels M l a b c t) (g : Generic P.full G)
    (em : E ∈ extension P.full G) : ∃ F T, HostPlan P G E F T := by
  obtain ⟨σ,m,n,rfl⟩ := (mem_extension _ _ _).mp em
  have k := v.steps B
  have s := k.2.2.base
  have r := (s.self B).times B (s.self B) s
  obtain ⟨H,h⟩ := entries_exist B P.full r.1 m n
  obtain ⟨T,tm,a,l,d⟩ := h.nice B k.2.2 (plain_chain B v P) r.2
  obtain ⟨Y,ym,sub,e⟩ := project_snd B s r.1 P.full.carrier_mem ⟨tm,l⟩ a
  obtain ⟨Z,zm,z⟩ := thin_support B v s ym sub
  obtain ⟨F,fm,f,w⟩ := disjoint_family B k.2.2 zm
  refine ⟨F,T,fm,f,tm,fun _ i _ j => d g _ (pair_mem_prod.mpr ⟨i,j⟩),?_⟩
  intro i x u r s q t o
  exact w i x u (z q.val ((e _).mpr ⟨_,(pair_mem_prod.mp (a t)).1,t⟩) x o)

def WordGuest (b a c F W : ZFSet.{u}) :=
  relation b a (fun i j => ∃ x ∈ c, pair i x ∈ F ∧ pair x j ∈ W)

theorem guest_mem (U : Space M) (am : a ∈ M) (bm : b ∈ M) (cm : c ∈ M) (f : F ∈ M) (w : W ∈ M) :
    WordGuest b a c F W ∈ M := by
  have y := (two f w).cons cm
  have z := (y.cons am).cons bm
  exact relation_mem U bm am y (Test.someIn U (parameter z 2).up.up
    ((Test.edge U Slot.new.up.up Slot.new (parameter z 3).up.up.up).and
      (Test.edge U Slot.new Slot.new.up (parameter z 4).up.up.up)))

def Response (P : Plain M a b c) (G : Set P.full.Conditions) (F T L K : ZFSet.{u}) :=
  ∀ i ∈ b, ∀ j ∈ a, ∀ x u v, pair i x ∈ F → (∃ p ∈ G, Positive P.full L p i u) →
    (∃ p ∈ G, Positive P.full K p j v) →
      ((∃ p ∈ G, ThinHas M p.val x j) ↔ ∃ p ∈ G, pair (pair u v) p.val ∈ T)

end IU1634.Internal

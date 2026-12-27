import CohenReals1794

/-! A family of bounded finite partial binary maps has finitely many members meeting every member compatibly. The induction deletes one conflicting coordinate. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

open IU1637Cohen

variable {X A : Type (u+1)}
def FiniteMap (s : Finset (X × Bool)) :=
  ∀ ⦃x b c⦄, (x,b) ∈ s → (x,c) ∈ s → b = c

def Agree (s t : Finset (X × Bool)) :=
  ∀ ⦃x b c⦄, (x,b) ∈ s → (x,c) ∈ t → b = c

theorem finite_conflicts (n : ℕ) (f : A → Finset (X × Bool))
    (m : ∀ i, FiniteMap (f i)) (h : ∀ i, (f i).card ≤ n) :
    ∃ S : Finset A, ∀ i, ∃ j ∈ S, Agree (f i) (f j) := by
  classical
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases empty : Nonempty A
    case neg => exact ⟨∅,fun i => (empty ⟨i⟩).elim⟩
    obtain ⟨a⟩ := empty
    have step (t : X × Bool) (ht : t ∈ f a) :
        ∃ S : Finset A, ∀ i, (t.1,!t.2) ∈ f i → ∃ j ∈ S, Agree (f i) (f j) := by
      let z := (t.1,!t.2)
      let B := {i // z ∈ f i}
      let g : B → Finset (X × Bool) := fun i => (f i.val).erase z
      have lt : n-1 < n := by have := (Finset.card_pos.mpr ⟨_,ht⟩).trans_le (h a); omega
      have mi (i : B) : FiniteMap (g i) :=
        fun _ _ _ u v => m i.val (Finset.mem_of_mem_erase u) (Finset.mem_of_mem_erase v)
      have ni (i : B) : (g i).card ≤ n-1 := by
        have l := (Finset.card_erase_lt_of_mem i.property).trans_le (h i.val)
        unfold g
        omega
      obtain ⟨S,r⟩ := ih _ lt g mi ni
      refine ⟨S.image Subtype.val,fun i hi => ?_⟩
      obtain ⟨j,hj,ag⟩ := r ⟨i,hi⟩
      refine ⟨_,Finset.mem_image_of_mem _ hj,?_⟩
      intro y b c hb hc
      by_cases eq : y = t.1
      · subst y
        exact (m i hb hi).trans (m j.val j.property hc)
      · exact ag (Finset.mem_erase.mpr ⟨fun h' => eq (Prod.mk.inj h').1,hb⟩)
          (Finset.mem_erase.mpr ⟨fun h' => eq (Prod.mk.inj h').1,hc⟩)
    choose! S r using step
    refine ⟨insert a ((f a).biUnion S),fun i => ?_⟩
    by_cases t : Agree (f i) (f a)
    · exact ⟨a,Finset.mem_insert_self _ _,t⟩
    unfold Agree at t
    push Not at t
    obtain ⟨x,b,c,hb,hc,ne⟩ := t
    have eq : (!c) = b := by cases b <;> cases c <;> simp_all
    obtain ⟨_,hj,u⟩ := r (x,c) hc i (show (x,!c) ∈ f i by rw [eq];exact hb)
    exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨_,hc,hj⟩),u⟩

theorem add_finite {κ : Cardinal.{u+1}} (p : Add κ) : p.graph.Finite := by
  have inj : Set.InjOn Prod.fst p.graph := by
    rintro ⟨x,b⟩ hb ⟨y,c⟩ hc (e : x = y)
    subst y
    exact Prod.ext rfl (p.functional hb hc)
  exact Set.finite_coe_iff.mp (lt_aleph0_iff_finite.mp
    ((mk_image_eq_of_injOn Prod.fst p.graph inj).symm.trans_lt p.small))

end IU1794.Extension.Internal.Ordinary.Total
end

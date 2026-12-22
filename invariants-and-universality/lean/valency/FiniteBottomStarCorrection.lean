module

public import PrintedLargeContinuumUpper

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper

open IU.Root
noncomputable section

variable {N V : Type u} {r b : Cardinal.{u}}

/-- A finite repair records one center and the finite set of genuine
neighbors which may remain at that center. -/
abbrev FiniteStarRule (N : Type u) := N × Finset N

/-- Several repairs act by intersection: a name is kept only if every
star rule that can see it permits it. -/
def repairNames (D : SimpleGraph N) (s : Set N) (R : Finset (FiniteStarRule N)) : Set N :=
  {y ∈ s | ∀ a ∈ R, D.Adj a.1 y → y ∈ a.2}

theorem repairNames_subset (D : SimpleGraph N) (s : Set N) (R : Finset (FiniteStarRule N)) :
    repairNames D s R ⊆ s := fun _ h => h.1

def repairNameBag (D : SimpleGraph N) (s : SmallSubset N r) (R : Finset (FiniteStarRule N)) :
    SmallSubset N r :=
  ⟨repairNames D s.val R,
    (Cardinal.mk_subtype_le_of_subset (repairNames_subset D s.val R)).trans s.property⟩

def finiteRepairFamily (D : SimpleGraph N) (A : Set (SmallSubset N r)) : Set (SmallSubset N r) :=
  Set.range (fun p : A × Finset (FiniteStarRule N) => repairNameBag D p.1.val p.2)

theorem mk_finset_le_budget {X : Type u} (hb : ℵ₀ ≤ b) (hx : Cardinal.mk X ≤ b) :
    Cardinal.mk (Finset X) ≤ b := by
  classical
  exact (Cardinal.mk_le_of_surjective (List.toFinset_surjective (α := X))).trans
    ((Cardinal.mk_list_le_max X).trans (max_le hb hx))

/-- Exhaustively closing under every finite list of repairs costs no more
than the original b bound, including finite or empty name carriers. -/
theorem finiteRepairFamily_card (D : SimpleGraph N) (A : Set (SmallSubset N r))
    (hb : ℵ₀ ≤ b) (hN : Cardinal.mk N ≤ b) (hA : Cardinal.mk A ≤ b) :
    Cardinal.mk (finiteRepairFamily D A) ≤ b := by
  have hRule : Cardinal.mk (FiniteStarRule N) ≤ b := by
    rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact (mul_le_mul' hN (mk_finset_le_budget hb hN)).trans_eq (Cardinal.mul_eq_self hb)
  apply Cardinal.mk_range_le.trans
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  exact (mul_le_mul' hA (mk_finset_le_budget hb hRule)).trans_eq (Cardinal.mul_eq_self hb)

theorem finiteRepairFamily_preserves_cofinal (D : SimpleGraph N) (A : Set (SmallSubset N r))
    (hA : ∀ s : SmallSubset N r, ∃ t ∈ A, s.val ⊆ t.val) :
    ∀ s : SmallSubset N r, ∃ t ∈ finiteRepairFamily D A, s.val ⊆ t.val := by
  intro s
  obtain ⟨t,ht,h⟩ := hA s
  refine ⟨repairNameBag D t ∅,⟨⟨⟨t,ht⟩,∅⟩,rfl⟩,?_⟩
  intro y hy
  exact ⟨h hy,fun _ ha => (Finset.notMem_empty _ ha).elim⟩

variable {G : SimpleGraph V} {D : SimpleGraph N} (e : G ↪g D)

def guestFiniteStarRules (F : Finset V) (hF : ∀ x ∈ F, valency G x < ℵ₀) :
    Finset (FiniteStarRule N) := by
  classical
  exact F.attach.image (fun x =>
    (e x.val,((Cardinal.lt_aleph0_iff_set_finite.mp (hF x.val x.property)).image e).toFinset))

theorem guestFiniteStarRule_mem (F : Finset V) (hF : ∀ x ∈ F, valency G x < ℵ₀)
    (x : V) (hx : x ∈ F) :
    (e x,((Cardinal.lt_aleph0_iff_set_finite.mp (hF x hx)).image e).toFinset) ∈ guestFiniteStarRules e F hF := by
  classical
  exact Finset.mem_image.mpr ⟨⟨x,hx⟩,Finset.mem_attach _ _,rfl⟩

/-- The heart of Wρ: trimming fake neighbors of finite-degree centers
never removes a required realized name. The output is exact on each
marked star, not necessarily exact as a set. -/
theorem finiteStarRepair_exact (F : Finset V) (hF : ∀ x ∈ F, valency G x < ℵ₀)
    {S A : Set N} (hSA : S ⊆ A) (hRange : S ⊆ Set.range e)
    (hStars : ∀ x ∈ F, e '' G.neighborSet x ⊆ S) :
    S ⊆ repairNames D A (guestFiniteStarRules e F hF) ∧
      ∀ x ∈ F,
        repairNames D A (guestFiniteStarRules e F hF) ∩ D.neighborSet (e x) =
          e '' G.neighborSet x := by
  classical
  have hKeep : S ⊆ repairNames D A (guestFiniteStarRules e F hF) := by
    intro y hy
    refine ⟨hSA hy,?_⟩
    intro rule hr hadj
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨z,rfl⟩ := hRange hy
    change e z ∈ ((Cardinal.lt_aleph0_iff_set_finite.mp (hF x.val x.property)).image e).toFinset
    exact (Set.Finite.mem_toFinset _).mpr ⟨z,e.map_adj_iff.mp hadj,rfl⟩
  refine ⟨hKeep,fun x hx => ?_⟩
  ext y
  constructor
  · rintro ⟨⟨_,hRules⟩,hadj⟩
    let rule : FiniteStarRule N :=
      (e x,((Cardinal.lt_aleph0_iff_set_finite.mp (hF x hx)).image e).toFinset)
    have hh : y ∈ rule.2 := hRules rule (guestFiniteStarRule_mem e F hF x hx) hadj
    exact (Set.Finite.mem_toFinset _).mp hh
  · rintro ⟨z,hz,rfl⟩
    exact ⟨hKeep (hStars x hx ⟨z,hz,rfl⟩),e.map_adj_iff.mpr hz⟩

/-- The genuine finite-correction catalogue with the printed cardinal
budget, ready for a bottom rank. Its definition is independent of the
guest, and the selected repaired bag has every required name and exact
marked stars. -/
theorem finiteRepair_catalogue_for_guest
    (A : Set (SmallSubset N r))
    (hA : ∀ s : SmallSubset N r, ∃ t ∈ A, s.val ⊆ t.val)
    (F : Finset V) (hF : ∀ x ∈ F, valency G x < ℵ₀) (S : SmallSubset N r)
    (hRange : S.val ⊆ Set.range e) (hStars : ∀ x ∈ F, e '' G.neighborSet x ⊆ S.val) :
    ∃ t ∈ finiteRepairFamily D A, S.val ⊆ t.val ∧
      ∀ x ∈ F, t.val ∩ D.neighborSet (e x) = e '' G.neighborSet x := by
  obtain ⟨a,ha,hSa⟩ := hA S
  let R := guestFiniteStarRules e F hF
  exact ⟨repairNameBag D a R,⟨⟨⟨a,ha⟩,R⟩,rfl⟩,
    finiteStarRepair_exact e F hF hSa hRange hStars⟩

end

#print axioms finiteRepairFamily_card
#print axioms finiteStarRepair_exact
#print axioms finiteRepair_catalogue_for_guest

end IU.ValencyUpper


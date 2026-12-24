import IUPrintedErasurePrefixMotionStock
import IUPrintedErasureFiniteSlotBackForthStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal TopologicalSpace
open scoped Classical ErasureNames
noncomputable section
set_option maxHeartbeats 3900000
variable {b : Ordinal.{u}} {r : Rank b}

def slotRequestMatch (x y : RawPlacementPresentation b) (p q : Before r×ℕ×ℕ) : Prop :=
  p.1=q.1 ∧ p.2.2=q.2.2 ∧ placementLetterEq x y p.1.1 p.2.1 q.2.1

theorem repeated_matched_fiber_infinite (x y : RawPlacementPresentation b)
    (q : Rank b) (i : ℕ) (h : ∃ j,placementLetterEq (repeatedRaw x) (repeatedRaw y) q i j) :
    {j | placementLetterEq (repeatedRaw x) (repeatedRaw y) q i j}.Infinite := by
  obtain ⟨j,hj⟩ := h
  have hj' : placementLetterEq (repeatedRaw y) y q j j.unpair.1 :=
    (letterEq_rewrite_left _ (fun _=>dropRepeat_surj) _ _ _ _ _).mpr (letterEq_refl y q _)
  have hx := letterEq_trans _ _ _ _ _ _ _ hj hj'
  apply (infinitelyMany_repeated_letter y q j.unpair.1).mono
  intro k hk
  exact letterEq_trans _ _ _ _ _ _ _ hx (letterEq_flip _ _ _ _ _ hk)

theorem alignPrefix_withFinite {x y : RawPlacementPresentation b} {C D : SlotRequirements r}
    (hL : ∀ q : Before r,∀ i,{j | placementLetterEq x y q.1 i j}.Infinite)
    (hR : ∀ q : Before r,∀ j,{i | placementLetterEq x y q.1 i j}.Infinite)
    (hC : (slotCylinder C).Nonempty) (hD : (slotCylinder D).Nonempty)
    (hmatch : List.Forall₂ (slotRequestMatch x y) C D) :
    ∃ π : PrefixMotion r,(∀ q : Before r,∀ i,placementLetterEq x y q.1 i (π q i)) ∧
      D=translateSlots π C := by
  obtain ⟨g,hg⟩ := hC
  obtain ⟨h,hh⟩ := hD
  let Z (q : Before r) :=
    ((((C.zip D).toFinset).filter (fun pq=>pq.1.1=q)).image (fun pq=>(pq.1.2.1,pq.2.2.1)))
  have form (q : Before r) (a : ℕ×ℕ) : a∈Z q ↔
      ∃ p t,(p,t)∈C.zip D ∧ p.1=q ∧ a=(p.2.1,t.2.1) := by
    simp only [Z,Finset.mem_image,Finset.mem_filter,List.mem_toFinset]
    constructor
    · rintro ⟨⟨p,t⟩,⟨h,hr⟩,rfl⟩
      exact ⟨p,t,h,hr,rfl⟩
    · rintro ⟨p,t,h,hr,rfl⟩
      exact ⟨(p,t),⟨h,hr⟩,rfl⟩
  have Zsound (q : Before r) (a : ℕ×ℕ) (ha : a∈Z q) : placementLetterEq x y q.1 a.1 a.2 := by
    obtain ⟨p,t,hm,hr,rfl⟩ := (form q a).mp ha
    have E := List.forall₂_zip hmatch hm
    exact hr ▸ E.2.2
  have zipMem {α : Type (u+1)} (p t : α) (l m : List α) (H : (p,t)∈l.zip m) : p∈l ∧ t∈m := by
    induction l generalizing m with
    | nil => simp at H
    | cons a l ih =>
      cases m with
      | nil => simp at H
      | cons z m =>
        rcases List.mem_cons.mp H with eq|hh
        · exact ⟨List.mem_cons.mpr (Or.inl (congrArg Prod.fst eq)),
            List.mem_cons.mpr (Or.inl (congrArg Prod.snd eq))⟩
        · exact ⟨List.mem_cons.mpr (Or.inr (ih m hh).1),List.mem_cons.mpr (Or.inr (ih m hh).2)⟩
  have Zsync (q : Before r) (a : ℕ×ℕ) (ha : a∈Z q) : g q a.1=h q a.2 := by
    obtain ⟨p,t,hm,hr,rfl⟩ := (form q a).mp ha
    have E := List.forall₂_zip hmatch hm
    have H := hg p (zipMem p t C D hm).1
    have K := hh t (zipMem p t C D hm).2
    simpa only [hr,← E.1] using H.trans (E.2.1.trans K.symm)
  let F (q : Before r) : PartialSlotMatching (placementLetterEq x y q.1) := {
    pairs := Z q
    sound := Zsound q
    compatible := fun p hp t ht=>by
      exact ⟨fun e=>(h q).injective ((Zsync q p hp).symm.trans ((congrArg (g q) e).trans (Zsync q t ht))),
        fun e=>(g q).injective ((Zsync q p hp).trans ((congrArg (h q) e).trans (Zsync q t ht).symm))⟩
  }
  have hF (q : Before r) := (F q).extends_permutation (hL q) (hR q)
  let π (q : Before r) := (hF q).choose
  refine ⟨π,fun q=>(hF q).choose_spec.1,?_⟩
  have point (p t : Before r×ℕ×ℕ) (hmem : (p,t)∈C.zip D) :
      t=(p.1,π p.1 p.2.1,p.2.2) := by
    have hs := List.forall₂_zip hmatch hmem
    have ha := (form p.1 (p.2.1,t.2.1)).mpr ⟨p,t,hmem,rfl,rfl⟩
    exact Prod.ext hs.1.symm (Prod.ext ((hF p.1).choose_spec.2 _ ha).symm hs.2.1.symm)
  have finish {l m : SlotRequirements r} (hlen : l.length=m.length)
      (h : ∀ p t,(p,t)∈l.zip m→t=(p.1,π p.1 p.2.1,p.2.2)) :
      m=translateSlots π l := by
    induction l generalizing m with
    | nil =>
      have hm : m=[] := List.length_eq_zero_iff.mp hlen.symm
      simp [hm,translateSlots]
    | cons p l ih =>
      cases m with
      | nil => simp at hlen
      | cons t m =>
        have ht := h p t (by simp)
        have ht' : m=translateSlots π l :=
          ih (Nat.succ.inj hlen) (fun p t hm=>h p t (by simp only [List.zip_cons_cons,List.mem_cons]; exact Or.inr hm))
        change t::m=(p.1,π p.1 p.2.1,p.2.2)::translateSlots π l
        rw [ht,ht']
  exact finish hmatch.length_eq point

theorem repeated_alignPrefix {x y : RawPlacementPresentation b} {C D : SlotRequirements r}
    (hPref : ∀ q : Before r,PlacementRosterLe (repeatedRaw x) (repeatedRaw y) q.1 ∧
        PlacementRosterLe (repeatedRaw y) (repeatedRaw x) q.1)
    (hC : (slotCylinder C).Nonempty) (hD : (slotCylinder D).Nonempty)
    (hmatch : List.Forall₂ (slotRequestMatch (repeatedRaw x) (repeatedRaw y)) C D) :
    ∃ π : PrefixMotion r,(∀ q : Before r,∀ i,
      placementLetterEq (repeatedRaw x) (repeatedRaw y) q.1 i (π q i)) ∧ D=translateSlots π C := by
  refine alignPrefix_withFinite (fun q i=>repeated_matched_fiber_infinite x y q.1 i ((hPref q).1 i))
    (fun q j=>?_ ) hC hD hmatch
  exact (repeated_matched_fiber_infinite y x q.1 j ((hPref q).2 j)).mono
    (fun _ h=>letterEq_flip _ _ _ _ _ h)

theorem translatedSlots_match {x y : RawPlacementPresentation b} (π : PrefixMotion r)
    (h : ∀ q : Before r,∀ i,placementLetterEq x y q.1 i (π q i)) (C : SlotRequirements r) :
    List.Forall₂ (slotRequestMatch x y) C (translateSlots π C) := by
  unfold translateSlots
  rw [List.forall₂_map_right_iff]
  exact lists_rel_refl (fun p=>⟨rfl,rfl,h p.1 p.2.1⟩) C

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.repeated_alignPrefix

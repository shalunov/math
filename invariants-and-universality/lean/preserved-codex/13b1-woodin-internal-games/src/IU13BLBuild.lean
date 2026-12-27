import IU13BLSize

/-! Ground constructions for complement, intersection and projection. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {n W U R S A B D i j p s X N : M.obj}
open IU13B1.SmallNames
variable {P : IU11121.Forcing.Order M.toSets} (C : Presentation P)
  {θ H Y : M.obj}

theorem make_neg (f : FitsTables M C.carrier U X) (A : M.obj) :
    ∃ B, M.mem B X ∧ NegTable M C.edges U A B := by
  obtain ⟨B,k⟩ := M.relate C.carrier U (push C.edges (M.env A))
    (fun s => ∀ q, M.atPair (s 2) q (s 0) → ¬ M.atPair (s 3) q (s 1)) (by int16410)
  exact ⟨B,f B k.1,fun p s a c => k.2 _ _ ((C.valid _).mpr ((diag C).mp a)) c⟩

theorem make_and (f : FitsTables M C.carrier U X) (A B : M.obj) :
    ∃ D, M.mem D X ∧ AndTable M C.edges U A B D := by
  obtain ⟨D,k⟩ := M.relate C.carrier U (push C.edges (push A (M.env B)))
    (fun s => ∃ q r, M.atPair (s 2) (s 0) q ∧ M.atPair (s 2) (s 0) r ∧
       M.atPair (s 3) q (s 1) ∧ M.atPair (s 4) r (s 1)) (by int16410)
  exact ⟨D,f _ k.1,fun _ _ a c => k.2 _ _ ((C.valid _).mpr ((diag C).mp a)) c⟩

theorem make_ex (f : FitsTables M C.carrier U X) (tu : Tuples M n W U) (i A : M.obj) :
    ∃ B, M.mem B X ∧ ExTable M C.edges n U i A B := by
  obtain ⟨B,k⟩ := M.relate C.carrier U (push U (push n (push i (M.env A))))
    (fun s => ∃ t, M.mem t (s 2) ∧
      (∀ a, M.mem a (s 3) → a ≠ s 4 → ∃ x, M.atPair (s 1) a x ∧ M.atPair t a x) ∧
        M.atPair (s 5) (s 0) t) (by int16410)
  change M.Rel C.carrier U B (fun p s => ∃ t, M.mem t U ∧
    (∀ a, M.mem a n → a ≠ i → ∃ x, M.atPair s a x ∧ M.atPair t a x) ∧ M.atPair A p t) at k
  refine ⟨_,f _ k.1,fun p s v hs => (k.2 _ _ ((C.valid _).mpr ((diag C).mp v)) hs).trans ?_⟩
  apply exists_congr
  intro t
  apply and_congr_right
  intro ht
  apply and_congr_left
  intro _
  have a := tu.1 _ hs
  have b := tu.1 _ ht
  constructor
  · intro h x hx e
    obtain ⟨_,p,q⟩ := h x hx e
    exact (map_at a p).trans (map_at b q).symm
  · intro h x hx e
    refine ⟨_,(a.2 _ hx).2,?_⟩
    rw [h x hx e]
    exact (b.2 _ hx).2

end IU13B1.Large.Lift

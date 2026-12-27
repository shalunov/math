import IU13BLRegion

/-! Boolean operations on the restrictions. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {n X Y U V F H J A B D E R S i j s t a u v : M.obj}

theorem project_set (u : codes M n X U) (d : M.sub D U) (i : M.obj) :
    ∃ L, project M n X D i L := by
  obtain ⟨L,r⟩ := M.cut U (push D (push n (M.env i)))
    (fun v => ∃ t, M.mem t (v 1) ∧ ∀ k y, M.mem k (v 2) → k ≠ v 3 →
      M.atPair t k y → M.atPair (v 0) k y) (by int16410)
  change ∀ s, M.mem s L ↔ M.mem s U ∧ ∃ t, M.mem t D ∧ ∀ k y, M.mem k n →
    k ≠ i → M.atPair t k y → M.atPair s k y at r
  refine ⟨L,fun s => (r _).trans ?_⟩
  constructor
  · rintro ⟨hs,t,ht,v⟩
    have mt := (u _).mp (d _ ht)
    exact ⟨_,ht,(u _).mp hs,mt,fun _ h ne => map_at ((u _).mp hs) (v _ _ h ne (mt.2 _ h).2)⟩
  · rintro ⟨t,ht,m,p,b⟩
    refine ⟨(u _).mpr m,_,ht,?_⟩
    intro k y hk ne l
    rw [← map_at p l,← b k hk ne]
    exact (m.2 _ hk).2

theorem Region.neg (u : Region M n A U F D B) (r : minus M U D R) (s : minus M F B S) :
    Region M n A U F R S := by
  refine ⟨fun _ h => ((r _).mp h).1,fun _ h => ((s _).mp h).1,?_⟩
  intro x y hx hy l
  rw [r,s,and_iff_right hx,and_iff_right hy,u.2.2 _ _ hx hy l]

theorem Region.inter (d : Region M n A U F D B) (u : Region M n A U F E V)
    (r : meet M D E R) (s : meet M B V S) : Region M n A U F R S := by
  refine ⟨fun _ h => d.1 _ ((r _).mp h).1,fun _ h => d.2.1 _ ((s _).mp h).1,?_⟩
  intro x y hx hy l
  rw [r,s,d.2.2 _ _ hx hy l,u.2.2 _ _ hx hy l]

end IU13B1.Large.Lift

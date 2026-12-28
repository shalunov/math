import IU13BNativeMSPowersetSmall

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem complete_on_small_index {k A U I F : M.obj}
    (filter : PowerFilter M A U) (c : CompleteOn M k U)
    (s : Small M k I) (fm : M.Map F I U) :
    ∃ B, M.mem B U ∧ ∀ i, M.mem i I → M.sub B (M.app F i) := by
  obtain ⟨d,dk,j,jm,ji⟩ := s
  have aU := filter.1
  obtain ⟨R,r⟩ := M.relate d U (push j (push F (M.env A)))
    (fun q => (∃ i, M.atPair (q 2) i (q 0) ∧ M.atPair (q 3) i (q 1)) ∨
      ((¬∃ i, M.atPair (q 2) i (q 0)) ∧ q 1 = q 4)) (by sets16410)
  change M.Rel d U R (fun x B =>
    (∃ i, M.atPair j i x ∧ M.atPair F i B) ∨
    ((¬∃ i, M.atPair j i x) ∧ B = A)) at r
  obtain ⟨G,gm,read⟩ := select r (by
    intro x xd
    by_cases h : ∃ i, M.atPair j i x
    · obtain ⟨i,ji'⟩ := h
      have z := fm.2 _ (pair_domain jm ji').1
      exact ⟨_,z.1,.inl ⟨_,ji',z.2⟩⟩
    · exact ⟨A,aU,.inr ⟨h,rfl⟩⟩)
  obtain ⟨B,bU,bd⟩ := c _ _ dk gm
  refine ⟨B,bU,fun i ii => ?_⟩
  have v := jm.2 _ ii
  rcases read _ v.1 with ⟨z,zj,zf⟩|⟨no,_⟩
  · have ez : z = i := ji _ _ (pair_domain jm zj).1 ii (map_at jm zj)
    exact (map_at fm (ez ▸ zf)) ▸ bd _ v.1
  · exact (no ⟨i,v.2⟩).elim

end IU13B1.Large

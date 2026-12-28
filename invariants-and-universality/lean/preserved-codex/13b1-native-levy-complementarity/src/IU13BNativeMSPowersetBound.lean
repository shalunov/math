import IU13BNativeMSJointTests

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
variable {M : ZFCModel.{0}}

theorem complete_free_measure_excludes_powerset_injection {k U d P : M.obj}
    (hU : Ultra M k U) (dk : M.mem d k)
    (pow : ∀ z, M.mem z P ↔ M.sub z d) : ¬M.AtMost k P := by
  rintro ⟨f,fm,fi⟩
  obtain ⟨R,r⟩ := M.relate d U (M.env f) (fun s =>
    (∀ a, M.mem a (s 1) → ∃ b, M.atPair (s 2) a b ∧ M.mem (s 0) b) ∨
    (∀ a, M.mem a (s 1) → ∃ b, M.atPair (s 2) a b ∧ ¬M.mem (s 0) b))
    (by sets16410)
  change M.Rel d U R (fun i X =>
    (∀ a, M.mem a X → ∃ b, M.atPair f a b ∧ M.mem i b) ∨
    (∀ a, M.mem a X → ∃ b, M.atPair f a b ∧ ¬M.mem i b)) at r
  obtain ⟨g,gm,gr⟩ := select r (by
    intro i id
    obtain ⟨A,hA⟩ := M.cut k (push f (M.env i))
      (fun s => ∃ b, M.atPair (s 1) (s 0) b ∧ M.mem (s 2) b) (by sets16410)
    change ∀ a, M.mem a A ↔ M.mem a k ∧ ∃ b, M.atPair f a b ∧ M.mem i b at hA
    rcases hU.decide A (fun a ha => ((hA a).mp ha).1) with hA' | ⟨B,hB,comp⟩
    · exact ⟨A,hA',Or.inl (fun a ha => ((hA a).mp ha).2)⟩
    · refine ⟨B,hB,Or.inr (fun a ha => ?_)⟩
      have ak := hU.sets _ hB _ ha
      refine ⟨_,(fm.2 _ ak).2,fun h => ?_⟩
      exact comp a ha ((hA a).mpr ⟨ak,_,(fm.2 _ ak).2,h⟩))
  obtain ⟨D,hD,ds⟩ := hU.complete d g dk gm
  obtain ⟨c,cD,_⟩ := hU.free D hD M.empty
  obtain ⟨a,aD,ac⟩ := hU.free D hD c
  have ak := hU.sets _ hD _ aD
  have ck := hU.sets _ hD _ cD
  apply ac
  apply fi _ _ ak ck
  apply M.laws.ext
  intro i
  have step i (id : M.mem i d) : M.mem i (M.app f a) ↔ M.mem i (M.app f c) := by
    rcases gr _ id with L | H
    · obtain ⟨x,fx,hx⟩ := L _ (ds _ id _ aD)
      obtain ⟨y,fy,hy⟩ := L _ (ds _ id _ cD)
      exact ⟨fun _ => (map_at fm fy).symm ▸ hy,fun _ => (map_at fm fx).symm ▸ hx⟩
    · obtain ⟨x,fx,hx⟩ := H _ (ds _ id _ aD)
      obtain ⟨y,fy,hy⟩ := H _ (ds _ id _ cD)
      exact ⟨fun ia => (hx ((map_at fm fx) ▸ ia)).elim,
        fun ic => (hy ((map_at fm fy) ▸ ic)).elim⟩
  exact ⟨fun ai => (step _ ((pow _).mp (fm.2 _ ak).1 _ ai)).mp ai,
    fun ci => (step _ ((pow _).mp (fm.2 _ ck).1 _ ci)).mpr ci⟩

end IU13B1.Large

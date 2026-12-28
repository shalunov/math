import IU13BNativeMSOmitMap

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def IncreasingSelector (M : ZFCModel.{0}) (i f : M.obj) :=
  ∀ a b, M.mem b i → M.mem a b → M.mem (M.app f a) (M.app f b)

theorem selector_last_cases {i j f : M.obj} (hi : M.mem i M.omega)
    (hj : M.mem j M.omega) (fm : M.Map f i (M.succ j))
    (inc : IncreasingSelector M i f) :
    (M.Map f i j) ∨ ∃ i', M.mem i' M.omega ∧ i = M.succ i' ∧ M.app f i' = j ∧
      ∃ p, M.Map p i' j ∧ IncreasingSelector M i' p ∧
        ∀ a, M.mem a i' → M.app p a = M.app f a := by
  classical
  by_cases hit : ∃ a, M.mem a i ∧ M.app f a = j
  · obtain ⟨a,ai,fa⟩ := hit
    have oa := M.omega_ord.2.1 _ hi
    have ow := M.omega_ord.2.1 _ hj
    have no_after b (bi : M.mem b i) : ¬M.mem a b := by
      intro ab
      have lt := inc _ _ bi ab
      rw [fa] at lt
      rcases (M.mem_succ _ _).mp (fm.2 _ bi).1 with p|p
      · exact not_self M j (ow _ p _ lt)
      · rw [p] at lt
        exact not_self M j lt
    have ieq : i = M.succ a := by
      apply M.laws.ext
      intro b
      rw [M.mem_succ]
      refine ⟨fun bi => ?_,fun e => e.elim (fun ba => oa _ ai _ ba) (fun e => e.symm ▸ ai)⟩
      rcases M.omega_ord.2.2 _ _ (M.omega_ord.1 _ hi _ bi) (M.omega_ord.1 _ hi _ ai) with e | e | e
      · exact .inr e
      · exact .inl e
      · exact (no_after _ bi e).elim
    have aw := M.omega_ord.1 _ hi _ ai
    obtain ⟨p,u⟩ := M.relate a j (M.env f) (fun s => M.atPair (s 2) (s 0) (s 1)) (by sets16410)
    change M.Rel a j p (M.atPair f) at u
    obtain ⟨pm,pa⟩ := u.map (by
      intro b ba
      have bf := fm.2 _ (oa _ ai _ ba)
      have lt := inc _ _ ai ba
      rw [fa] at lt
      exact ⟨_,lt,bf.2,fun _ _ p => (map_at fm p).symm⟩)
    have same b (ba : M.mem b a) := (map_at fm (pa _ ba)).symm
    exact .inr ⟨a,aw,ieq,fa,p,pm,fun b c ca bc => by
      rw [same _ (M.omega_ord.2.1 _ aw _ ca _ bc),same _ ca]
      exact inc _ _ (oa _ ai _ ca) bc,same⟩
  · exact .inl ⟨fm.1,fun a aa => ⟨(M.mem_succ _ _).mp (fm.2 _ aa).1 |>.resolve_right
      (fun eq => hit ⟨a,aa,eq⟩),(fm.2 _ aa).2⟩⟩

end IU13B1.Large

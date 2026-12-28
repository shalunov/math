import IU13BNativeMSProduct

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M : ZFCModel.{u}}

def MeasureLess (M : ZFCModel.{u}) (U f g : M.obj) : Prop :=
  LargePred M U (fun a => M.mem (M.app f a) (M.app g a))

theorem no_internal_measure_descent {k U F h α : M.obj} (hU : Ultra M k U)
    (hk : M.mem M.omega k) (hh : M.Map h M.omega F)
    (hmap : ∀ f, M.mem f F → M.Map f k α)
    (dec : ∀ n, M.mem n M.omega →
      MeasureLess M U (M.app h (M.succ n)) (M.app h n)) : False := by
  obtain ⟨R,hR⟩ := M.relate M.omega U (M.env h)
    (fun s => ∀ a, M.mem a (s 1) → ∃ t f g i j,
      t = M.succ (s 0) ∧ M.atPair (s 2) t f ∧ M.atPair (s 2) (s 0) g ∧
      M.atPair f a i ∧ M.atPair g a j ∧ M.mem i j) (by sets16410)
  change M.Rel M.omega U R (fun n Y => ∀ a, M.mem a Y → ∃ t f g i j,
    t = M.succ n ∧ M.atPair h t f ∧ M.atPair h n g ∧
    M.atPair f a i ∧ M.atPair g a j ∧ M.mem i j) at hR
  obtain ⟨D,mD,hD⟩ := select hR (fun n hn => by
    obtain ⟨Y,hY,p⟩ := dec n hn
    refine ⟨Y,hY,fun a ha => ?_⟩
    have hs := hh.2 _ (M.laws.infinity.1.2 _ hn)
    have ht := hh.2 _ hn
    have ha' := hU.sets _ hY _ ha
    exact ⟨_,_,_,_,_,rfl,hs.2,ht.2,(hmap _ hs.1).2 _ ha' |>.2,
      (hmap _ ht.1).2 _ ha' |>.2,p _ ha⟩)
  obtain ⟨Y,hY,sub⟩ := hU.complete M.omega D hk mD
  obtain ⟨a,ha,_⟩ := hU.free _ hY M.empty
  have ak := hU.sets _ hY _ ha
  obtain ⟨B,b⟩ := M.cut α (push M.omega (push h (M.env a)))
    (fun s => ∃ n f, M.mem n (s 1) ∧ M.atPair (s 2) n f ∧
      M.atPair f (s 3) (s 0)) (by sets16410)
  change ∀ i, M.mem i B ↔ M.mem i α ∧ ∃ n f, M.mem n M.omega ∧
    M.atPair h n f ∧ M.atPair f a i at b
  have z := hh.2 _ M.laws.infinity.1.1
  have z' := (hmap _ z.1).2 _ ak
  obtain ⟨i,hi,least⟩ := M.laws.foundation B
    (nonempty_set ((b _).mpr ⟨z'.1,_,_,M.laws.infinity.1.1,z.2,z'.2⟩))
  obtain ⟨_,n,f,hn,hnf,hfi⟩ := (b _).mp hi
  obtain ⟨_,g,f',j,i',rfl,hng,hnf',hgj,hf'i',ji'⟩ := hD _ hn a (sub _ hn a ha)
  have fe := (map_at hh hnf').symm.trans (map_at hh hnf)
  have ma := hmap _ ((pair_domain hh hnf).2)
  have ie := (map_at ma (fe ▸ hf'i')).symm.trans (map_at ma hfi)
  exact least j (ie ▸ ji') ((b _).mpr ⟨(pair_domain (hmap _ (pair_domain hh hng).2) hgj).2,
    _,_,M.laws.infinity.1.2 _ hn,hng,hgj⟩)

end IU13B1.Large

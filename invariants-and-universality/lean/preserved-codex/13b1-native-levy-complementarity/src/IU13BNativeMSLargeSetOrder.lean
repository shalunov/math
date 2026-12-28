import IU13BNativeMSRamsey

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem positive_set_not_small {k U A : M.obj} (hU : Ultra M k U) (aU : M.mem A U) :
    ¬Small M k A := by
  intro sm
  obtain ⟨R,r⟩ := M.relate A U (M.env A)
    (fun s => ∀ b, M.mem b (s 1) → b ≠ s 0) (by sets16410)
  change M.Rel A U R (fun a Y => ∀ b, M.mem b Y → b ≠ a) at r
  obtain ⟨F,m,h⟩ := select r (by
    intro a ha
    obtain ⟨D,d⟩ := M.cut k (M.env a) (fun s => s 0 = s 1) (by sets16410)
    change ∀ b, M.mem b D ↔ M.mem b k ∧ b = a at d
    rcases hU.decide D (fun b hb => ((d b).mp hb).1) with e|⟨Y,hY,p⟩
    · obtain ⟨b,bd,bn⟩ := hU.free _ e a
      exact (bn ((d b).mp bd).2).elim
    · exact ⟨Y,hY,fun b hb e => p _ hb ((d b).mpr ⟨hU.sets _ hY _ hb,e⟩)⟩)
  obtain ⟨Y,hY,p⟩ := small_family_intersection hU sm m
  obtain ⟨Z,hZ,za,zy⟩ := hU.inter _ _ aU hY
  obtain ⟨a,ha,_⟩ := hU.free _ hZ M.empty
  exact h _ (za _ ha) _ (p _ (za _ ha) _ (zy _ ha)) rfl

theorem positive_set_order_embed {k U H : M.obj} (hU : Ultra M k U) (hk : M.Ordinal k)
    (hH : M.mem H U) :
    ∃ f, M.Map f k H ∧ ∀ i j, M.mem i k → M.mem j k → M.mem i j →
      M.mem (M.app f i) (M.app f j) := by
  obtain ⟨R,r⟩ := M.relate H H (M.env H) (fun s => M.mem (s 0) (s 1)) (by sets16410)
  change M.Rel H H R M.mem at r
  have wf : InternallyWellFounded M H R := by
    intro B sub ⟨a,ha⟩
    obtain ⟨b,hb,min⟩ := M.laws.foundation _ (nonempty_set ha)
    exact ⟨b,hb,fun c hc cb => min _ ((r.2 _ _ (sub _ hc) (sub _ hb)).mp cb) hc⟩
  have sep : ∀ x y, M.mem x H → M.mem y H → x ≠ y →
      ∃ z, M.mem z H ∧
        ((M.atPair R z x ∧ ¬ M.atPair R z y) ∨ (M.atPair R z y ∧ ¬ M.atPair R z x)) := by
    intro x y hx hy ne
    rcases hk.2.2 _ _ (hU.sets _ hH _ hx) (hU.sets _ hH _ hy) with e|e|e
    · exact (ne e).elim
    · exact ⟨x,hx,.inr ⟨(r.2 _ _ hx hy).mpr e,fun a => not_self M _ ((r.2 _ _ hx hx).mp a)⟩⟩
    · exact ⟨y,hy,.inl ⟨(r.2 _ _ hy hx).mpr e,fun a => not_self M _ ((r.2 _ _ hy hy).mp a)⟩⟩
  obtain ⟨S,G,gm,go,gi,st,iso⟩ := actual_internal_mostowski wf sep
  have os : M.Ordinal S := by
    refine ⟨st,?_,?_⟩
    · intro x hx y yx z zy
      obtain ⟨a,ha,rfl⟩ := go _ hx
      obtain ⟨b,hb,rfl⟩ := go _ (st _ hx _ yx)
      obtain ⟨c,hc,rfl⟩ := go _ (st _ (st _ hx _ yx) _ zy)
      exact (iso _ _ hc ha).mpr ((r.2 _ _ hc ha).mpr
        (hk.2.1 _ (hU.sets _ hH _ ha) _ ((r.2 _ _ hb ha).mp ((iso _ _ hb ha).mp yx)) _
          ((r.2 _ _ hc hb).mp ((iso _ _ hc hb).mp zy))))
    · intro x y hx hy
      obtain ⟨a,ha,rfl⟩ := go _ hx
      obtain ⟨b,hb,rfl⟩ := go _ hy
      rcases hk.2.2 _ _ (hU.sets _ hH _ ha) (hU.sets _ hH _ hb) with e|e|e
      · exact .inl (congrArg (M.app G) e)
      · exact .inr (.inl ((iso _ _ ha hb).mpr ((r.2 _ _ ha hb).mpr e)))
      · exact .inr (.inr ((iso _ _ hb ha).mpr ((r.2 _ _ hb ha).mpr e)))
  have ks : M.sub k S := by
    rcases ord_compare os hk with h | h
    · exact h
    · exact (positive_set_not_small hU hH ⟨S,h,G,gm,gi⟩).elim
  obtain ⟨J,jm,ji,jo,inv⟩ := inverse gm gi go
  have inv' x (xs : M.mem x S) : M.app G (M.app J x) = x := by
    obtain ⟨a,ah,e⟩ := go _ xs
    rw [←e,inv _ ah]
  obtain ⟨f,spec⟩ := M.relate k H (M.env J) (fun s => M.atPair (s 2) (s 0) (s 1)) (by sets16410)
  change M.Rel k H f (M.atPair J) at spec
  obtain ⟨fm,fp⟩ := spec.map (by
    intro i ik
    have z := jm.2 _ (ks _ ik)
    exact ⟨_,z.1,z.2,fun _ _ e => (map_at jm e).symm⟩)
  refine ⟨f,fm,fun i j ik jk ij => ?_⟩
  have fi := (map_at jm (fp _ ik)).symm
  have fj := (map_at jm (fp _ jk)).symm
  rw [fi,fj]
  apply (r.2 _ _ (jm.2 _ (ks _ ik)).1 (jm.2 _ (ks _ jk)).1).mp
  apply (iso _ _ (jm.2 _ (ks _ ik)).1 (jm.2 _ (ks _ jk)).1).mp
  rw [inv' _ (ks _ ik),inv' _ (ks _ jk)]
  exact ij

end IU13B1.Large

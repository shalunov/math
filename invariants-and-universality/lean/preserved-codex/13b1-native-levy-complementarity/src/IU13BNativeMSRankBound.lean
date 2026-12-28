import IU13BNativeMSActualWFRank

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem internal_ordinal_subset_collapse {α X : M.obj} (o : M.Ordinal α)
    (sub : M.sub X α) :
    ∃ T G, M.Ordinal T ∧ M.Map G X T ∧ M.Onto G X T ∧ M.InjOn G X ∧
      ∀ a b, M.mem a X → M.mem b X → (M.mem (M.app G a) (M.app G b) ↔ M.mem a b) := by
  obtain ⟨R,r⟩ := M.relate X X (M.env X) (fun s => M.mem (s 0) (s 1)) (by sets16410)
  change M.Rel X X R M.mem at r
  have wf : InternallyWellFounded M X R := by
    intro A s ⟨x,hx⟩
    obtain ⟨z,hz,min⟩ := M.laws.foundation _ (nonempty_set hx)
    exact ⟨z,hz,fun y hy edge => min _ ((r.2 _ _ (s _ hy) (s _ hz)).mp edge) hy⟩
  have sep : ∀ x y, M.mem x X → M.mem y X → x ≠ y →
       ∃ z, M.mem z X ∧
          ((M.atPair R z x ∧ ¬M.atPair R z y) ∨ (M.atPair R z y ∧ ¬M.atPair R z x)) := by
    intro a b ax bx ne
    rcases o.2.2 _ _ (sub _ ax) (sub _ bx) with e|e|e
    · exact (ne e).elim
    · exact ⟨a,ax,.inr ⟨(r.2 _ _ ax bx).mpr e,fun h => not_self M _ ((r.2 _ _ ax ax).mp h)⟩⟩
    · exact ⟨b,bx,.inl ⟨(r.2 _ _ bx ax).mpr e,fun h => not_self M _ ((r.2 _ _ bx bx).mp h)⟩⟩
  obtain ⟨T,G,gm,onto,inj,tr,e⟩ := actual_internal_mostowski wf sep
  have law a b (aX : M.mem a X) (bX : M.mem b X) := (e _ _ aX bX).trans (r.2 _ _ aX bX)
  refine ⟨T,G,⟨tr,?_,?_⟩,gm,onto,inj,law⟩
  · intro a at' b ba c cb
    obtain ⟨x,xX,rfl⟩ := onto _ at'
    obtain ⟨y,yX,rfl⟩ := onto _ (tr _ at' _ ba)
    obtain ⟨z,zX,rfl⟩ := onto _ (tr _ (tr _ at' _ ba) _ cb)
    exact (law _ _ zX xX).mpr (o.2.1 _ (sub _ xX) _ ((law _ _ yX xX).mp ba) _
      ((law _ _ zX yX).mp cb))
  · intro a b aT bT
    obtain ⟨x,xX,rfl⟩ := onto _ aT
    obtain ⟨y,yX,rfl⟩ := onto _ bT
    exact (o.2.2 _ _ (sub _ xX) (sub _ yX)).elim (fun e => .inl (congrArg (M.app G) e)) (fun e =>
      e.elim (fun e => .inr (.inl ((law _ _ xX yX).mpr e)))
        (fun e => .inr (.inr ((law _ _ yX xX).mpr e))))

theorem internal_wf_rank_below_uniform_bound {B R θ : M.obj}
    (oθ : M.Ordinal θ) (large : ¬M.AtMost θ B)
    (wf : InternallyWellFounded M B R) :
    ∃ r, M.Map r B θ ∧
      ∀ x y, M.mem x B → M.mem y B → M.atPair R y x →
        M.mem (M.app r y) (M.app r x) := by
  obtain ⟨α,f,oa,fm,rank⟩ := actual_internal_wf_ordinal_rank wf
  obtain ⟨X,hX⟩ := M.cut α (M.env f)
    (fun q => ∃ x, M.atPair (q 1) x (q 0)) (by sets16410)
  change ∀ a, M.mem a X ↔ M.mem a α ∧ ∃ x, M.atPair f x a at hX
  have fX : M.Map f B X := ⟨fm.1,fun a aB =>
    ⟨(hX _).mpr ⟨(fm.2 _ aB).1,_,(fm.2 _ aB).2⟩,(fm.2 _ aB).2⟩⟩
  obtain ⟨T,G,oT,mG,oG,iG,l⟩ := internal_ordinal_subset_collapse oa (fun a ha => ((hX a).mp ha).1)
  obtain ⟨I,mI,iI,_,_⟩ := inverse mG iG oG
  obtain ⟨L,src⟩ := M.relate X B (M.env f) (fun q => M.atPair (q 2) (q 1) (q 0)) (by sets16410)
  change M.Rel X B L (fun a x => M.atPair f x a) at src
  obtain ⟨L',mL,p⟩ := select src (by
    intro a aX
    obtain ⟨_,x,fx⟩ := (hX _).mp aX
    exact ⟨x,(pair_domain fm fx).1,fx⟩)
  have iL : M.InjOn L' X := fun a b aX bX e =>
    (map_at fm (p _ aX)).symm.trans (map_at fm (e.symm ▸ p _ bX))
  have TB : M.AtMost T B := IU16410.ZFCModel.trans ⟨I,mI,iI⟩ ⟨L',mL,iL⟩
  have s : M.sub T θ := by
    rcases ord_compare oθ oT with e|e
    · exact e
    · exact (large (IU16410.ZFCModel.trans (sub_bound (oT.1 _ e)) TB)).elim
  obtain ⟨r,mr,read⟩ := internal_map_compose fX mG
  refine ⟨r,⟨mr.1,fun a aB => ⟨s _ (mr.2 _ aB).1,(mr.2 _ aB).2⟩⟩,
    fun x y xB yB yx => ?_⟩
  rw [read _ xB,read _ yB]
  exact (l _ _ (fX.2 _ yB).1 (fX.2 _ xB).1).mpr (rank _ _ xB yB yx)

end IU13B1.Large

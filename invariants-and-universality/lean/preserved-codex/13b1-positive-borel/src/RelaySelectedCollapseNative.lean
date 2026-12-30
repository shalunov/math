import RelaySelectedComparisonsNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- Separate any two distinct points in one common transitive stage.
Collapsing the image and composing all charts with the same collapse
produces a transitive target for the original directed diagram. -/
theorem actual_selected_mount_collapse {I O L J X T C B : M.obj}
    (dr : CodedDirected M I O) (d : ActualDirectedElementaryDiagram M I O L J)
    (lm : M.Map L I X) (bd : ∀ s, M.mem s I → M.sub (M.app L s) X)
    (mt : ActualDirectedLimitMount M I O L J T C B) :
    ∃ U c C' B', M.Map c T U ∧ M.Onto c T U ∧ M.InjOn c T ∧ M.isTrans U ∧
      ActualDirectedLimitMount M I O L J U C' B' ∧
      ∀ s, M.mem s I → ∀ x, M.mem x (M.app L s) →
        M.app (M.app B' s) x = M.app c (M.app (M.app B s) x) := by
  have stage s (si : M.mem s I) := actual_directed_limit_mount_elementary dr d mt lm bd si
  have sep : ∀ u v, M.mem u T → M.mem v T → u ≠ v →
      ∃ w, M.mem w T ∧ Separates M w u v := by
    intro u v ut vt ne
    obtain ⟨s,x,si,xs,xu⟩ := mt.cover _ ut
    obtain ⟨t,y,ti,yt,yv⟩ := mt.cover _ vt
    obtain ⟨r,ri,sr,tr⟩ := dr.directed _ _ si ti
    obtain ⟨f,sf⟩ := d.arrow _ _ si ri sr
    obtain ⟨g,tg⟩ := d.arrow _ _ ti ri tr
    have fx := ((d.admissible _ _ _ si ri sr sf).1.2 _ xs).1
    have gy := ((d.admissible _ _ _ ti ri tr tg).1.2 _ yt).1
    have fu := (mt.commute _ _ _ _ si ri sr sf xs).trans xu
    have gv := (mt.commute _ _ _ _ ti ri tr tg yt).trans yv
    have distinct : M.app f x ≠ M.app g y :=
      fun eq => ne (fu.symm.trans ((congrArg (M.app (M.app B r)) eq).trans gv))
    have witness : ∃ z, Separates M z (M.app f x) (M.app g y) := by
      apply Classical.byContradiction
      intro bad
      apply distinct
      apply M.laws.ext
      intro z
      exact ⟨fun zx => Classical.byContradiction (fun zy => bad ⟨z,.inl ⟨zx,zy⟩⟩),
        fun zy => Classical.byContradiction (fun zx => bad ⟨z,.inr ⟨zy,zx⟩⟩)⟩
    obtain ⟨z,dis⟩ := witness
    have zr := dis.elim (fun a => d.ranks _ ri _ fx _ a.1) (fun a => d.ranks _ ri _ gy _ a.1)
    have e := stage _ ri
    have left := e.mem_iff zr fx
    have right := e.mem_iff zr gy
    rw [fu] at left
    rw [gv] at right
    refine ⟨_,(e.1.2 _ zr).1,?_⟩
    exact dis.elim (fun a => .inl ⟨left.mpr a.1,fun p => a.2 (right.mp p)⟩)
      (fun a => .inr ⟨right.mpr a.1,fun p => a.2 (left.mp p)⟩)
  obtain ⟨U,c,cm,onto,inj,tu,mem⟩ := collapse_extensional_factor_image sep
  have cc : M.mem c (M.pair c c) := (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  obtain ⟨Z,z⟩ := intrinsic_seed_constant_map (D := I) cc
  have same s (si : M.mem s I) : M.app Z s = c := map_at z.1.map (z.2 _ si)
  obtain ⟨C',B',bm,ev⟩ := actual_copied_map_roster (X := M.app L) (Y := fun _ => T)
    (Q := U) mt.maps z.1.map bd (fun _ si => (stage _ si).1)
    (fun s si => by rw [same _ si]; exact cm)
  have read s (si : M.mem s I) x (xs : M.mem x (M.app L s)) :
      M.app (M.app B' s) x = M.app c (M.app (M.app B s) x) := by
    rw [(ev _ si).2 _ xs,same _ si]
  refine ⟨U,c,C',B',cm,onto,inj,tu,⟨bm,?_,?_,?_⟩,read⟩
  · intro s si
    have m := (ev _ si).1
    refine ⟨LevyGraph.of_map m,?_⟩
    intro x y u v xu yv
    have xs := (pair_domain m xu).1
    have ys := (pair_domain m yv).1
    have e := stage _ si
    have xt := (e.1.2 _ xs).1
    have yt := (e.1.2 _ ys).1
    rw [← map_at m xu,← map_at m yv,read _ si _ xs,read _ si _ ys]
    exact ⟨⟨congrArg (fun a => M.app c (M.app (M.app B s) a)),
      fun eq => e.2.1 _ _ xs ys (inj _ _ xt yt eq)⟩,
      (e.mem_iff xs ys).symm.trans (mem _ _ xt yt).symm⟩
  · intro s t f x si ti st ar xs
    have ft := ((d.admissible _ _ _ si ti st ar).1.2 _ xs).1
    rw [read _ ti _ ft,read _ si _ xs,mt.commute _ _ _ _ si ti st ar xs]
  · intro u uu
    obtain ⟨x,xt,xu⟩ := onto _ uu
    obtain ⟨s,y,si,ys,yx⟩ := mt.cover _ xt
    exact ⟨s,y,si,ys,(read _ si _ ys).trans ((congrArg (M.app c) yx).trans xu)⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets

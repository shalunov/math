import RelaySelectedStrengthComparisonsNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- Foundation applied to the internal relation rules out a least point
related to a different point. The relation need only cover both sets. -/
theorem actual_selected_rigid {X Y R : M.obj} {P : M.obj → M.obj → Prop}
    (tx : M.isTrans X) (ty : M.isTrans Y) (r : M.Rel X Y R P)
    (left : ∀ x, M.mem x X → ∃ y, M.mem y Y ∧ P x y)
    (right : ∀ y, M.mem y Y → ∃ x, M.mem x X ∧ P x y)
    (atoms : ∀ x y u v, M.mem x X → M.mem y Y → M.mem u X → M.mem v Y →
      P x y → P u v → (M.mem x u ↔ M.mem y v)) :
    X = Y ∧ ∀ x y, M.mem x X → M.mem y Y → P x y → x = y := by
  obtain ⟨D,d⟩ := M.cut X (M.env R)
    (fun z => ∃ y, M.atPair (z 1) (z 0) y ∧ z 0 ≠ y) (by int16410)
  change ∀ x, M.mem x D ↔ M.mem x X ∧ ∃ y, M.atPair R x y ∧ x ≠ y at d
  have bad x y (xx : M.mem x X) (yy : M.mem y Y) (xy : P x y) (ne : x ≠ y) :
      M.mem x D := (d _).mpr ⟨xx,y,(r.2 _ _ xx yy).mpr xy,ne⟩
  have fixed x y (xx : M.mem x X) (yy : M.mem y Y) (xy : P x y) : x = y := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨u,ud,least⟩ := M.laws.foundation D (nonempty_set (bad _ _ xx yy xy ne))
    obtain ⟨ux,v,edge,diff⟩ := (d _).mp ud
    have vy : M.mem v Y := by
      obtain ⟨a,b,_,by',eq⟩ := r.1 _ edge
      exact (ordered_inj (M := M) eq).2.symm ▸ by'
    have uv := (r.2 _ _ ux vy).mp edge
    have below a b (au : M.mem a u) (byy : M.mem b Y) (ab : P a b) : a = b :=
      Classical.byContradiction fun n => least _ au (bad _ _ (tx _ ux _ au) byy ab n)
    apply diff
    apply M.laws.ext
    intro z
    constructor
    · intro zu
      have zx := tx _ ux _ zu
      obtain ⟨w,wy,zw⟩ := left _ zx
      have wv := (atoms _ _ _ _ zx wy ux vy zw uv).mp zu
      exact (below _ _ zu wy zw).symm ▸ wv
    · intro zv
      have zy := ty _ vy _ zv
      obtain ⟨w,wx,wz⟩ := right _ zy
      have wu := (atoms _ _ _ _ wx zy ux vy wz uv).mpr zv
      exact (below _ _ wu zy wz) ▸ wu
  refine ⟨M.laws.ext _ _ (fun z => ?_),fixed⟩
  constructor
  · intro zx
    obtain ⟨w,wy,zw⟩ := left _ zx
    exact (fixed _ _ zx wy zw).symm ▸ wy
  · intro zy
    obtain ⟨w,wx,wz⟩ := right _ zy
    exact (fixed _ _ wx zy wz) ▸ wx

/-- The common representatives determine the whole transitive quotient
and its quotient map. -/
theorem actual_selected_row_unique {D F A S T q S' T' q' : M.obj}
    (tx : M.isTrans T) (ty : M.isTrans T')
    (I : ExactSeedQuotient M D F A S T q)
    (I' : ExactSeedQuotient M D F A S' T' q') : S = S' ∧ T = T' ∧ q = q' := by
  have stocks : S = S' := M.laws.ext _ _ (fun f => (I.stock f).trans (I'.stock f).symm)
  subst S'
  obtain ⟨R,r⟩ := M.relate T T' (push q (M.env q'))
    (fun z => ∃ f, M.atPair (z 2) f (z 0) ∧ M.atPair (z 3) f (z 1)) (by sets16410)
  change M.Rel T T' R (fun x y => ∃ f, M.atPair q f x ∧ M.atPair q' f y) at r
  obtain ⟨targets,fixed⟩ := actual_selected_rigid tx ty r (by
    intro x xt
    obtain ⟨f,fs,rfl⟩ := I.onto _ xt
    exact ⟨_,(I'.map.2 _ fs).1,f,(I.map.2 _ fs).2,(I'.map.2 _ fs).2⟩) (by
    intro y yt
    obtain ⟨f,fs,rfl⟩ := I'.onto _ yt
    exact ⟨_,(I.map.2 _ fs).1,f,(I.map.2 _ fs).2,(I'.map.2 _ fs).2⟩) (by
    rintro x y u v _ _ _ _ ⟨f,fx,fy⟩ ⟨g,gu,gv⟩
    have fs := (pair_domain I.map fx).1
    have gs := (pair_domain I.map gu).1
    rw [← map_at I.map fx,← map_at I'.map fy,← map_at I.map gu,← map_at I'.map gv]
    exact (I.atomic _ _ false fs gs).trans (I'.atomic _ _ false fs gs).symm)
  subst T'
  refine ⟨rfl,rfl,M.map_ext I.map I'.map ?_⟩
  intro f fs
  exact fixed _ _ (I.map.2 _ fs).1 (I'.map.2 _ fs).1
    ⟨f,(I.map.2 _ fs).2,(I'.map.2 _ fs).2⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets

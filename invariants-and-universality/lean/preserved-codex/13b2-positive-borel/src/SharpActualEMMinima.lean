import SharpActualEMSelectorHull

set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Pull back an ordinal order supplied by internal Choice. Foundation
is applied only to the internal image of each nonempty subset. This
order suffices for local hulls and has no claimed level coherence. -/
theorem sharp_actual_em_minima (V : ZFCModel.{0}) (U : V.obj) :
    ∃ O, sharpEMMinima V U O := by
  obtain ⟨α,oa,f,fm,inj,_⟩ := V.laws.choice U
  obtain ⟨O,rel⟩ := V.relate U U (V.env f)
    (fun s => ∃ i j, V.atPair (s 2) (s 0) i ∧ V.atPair (s 2) (s 1) j ∧ V.mem i j)
    (by int16410)
  change V.Rel U U O (fun x y => ∃ i j, V.atPair f x i ∧ V.atPair f y j ∧ V.mem i j) at rel
  have read (x y : V.obj) (xu : V.mem x U) (yu : V.mem y U) :
      V.atPair O x y ↔ V.mem (V.app f x) (V.app f y) := by
    refine (rel.2 _ _ xu yu).trans ?_
    constructor
    · rintro ⟨i,j,xi,yj,ij⟩
      rwa [map_at fm xi,map_at fm yj]
    · exact fun h => ⟨_,_,(fm.2 _ xu).2,(fm.2 _ yu).2,h⟩
  refine ⟨O,?_,?_⟩
  · intro x y xu yu xy yx
    have lt := (read _ _ xu yu).mp xy
    have gt := (read _ _ yu xu).mp yx
    exact IU16410.not_self V _ (oa.2.1 _ (fm.2 _ xu).1 _ gt _ lt)
  · rintro X sub ⟨z,zx⟩
    obtain ⟨Y,yr⟩ := V.cut α (push X (V.env f))
      (fun s => ∃ x, V.mem x (s 1) ∧ V.atPair (s 2) x (s 0)) (by int16410)
    change ∀ i, V.mem i Y ↔ V.mem i α ∧ ∃ x, V.mem x X ∧ V.atPair f x i at yr
    have image (x : V.obj) (xx : V.mem x X) : V.mem (V.app f x) Y :=
      (yr _).mpr ⟨(fm.2 _ (sub _ xx)).1,x,xx,(fm.2 _ (sub _ xx)).2⟩
    obtain ⟨i,iy,least⟩ := V.laws.foundation Y (nonempty_set (image z zx))
    obtain ⟨_,x,xx,xi⟩ := (yr _).mp iy
    have xu := sub _ xx
    refine ⟨x,xx,fun y yx => ?_⟩
    have yu := sub _ yx
    rcases oa.2.2 _ _ (fm.2 _ xu).1 (fm.2 _ yu).1 with e|lt|gt
    · exact .inl (inj _ _ xu yu e)
    · exact .inr ((read _ _ xu yu).mpr lt)
    · rw [map_at fm xi] at gt
      exact (least _ gt (image y yx)).elim

end IU13B2.Dyadic.InternalTree.Loom

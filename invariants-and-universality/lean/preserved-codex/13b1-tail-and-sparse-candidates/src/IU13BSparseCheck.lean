import IU13BSparseImage

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}

theorem label (w : Visible ι I G) (h : p ∈ G) (k : M.mem p C) (d : Checked M C x u) :
    interpret N I (ι.j u) = ι.j x := by
  obtain ⟨T,v,l⟩ := d
  obtain ⟨A,t,a⟩ := ground_transitive_cover M T
  have r := trans_image ι t
  have b := (ι.mem _ _).mpr a
  obtain ⟨R,g,e⟩ := Read.evaluate r I
  obtain ⟨Y,c⟩ := N.cut (ι.j A) (push (ι.j T) (N.env g))
    (fun s => ∃ z y, N.atPair (s 1) (s 0) z ∧ N.atPair (s 2) z y ∧ y ≠ s 0) (by int16410)
  change ∀ i, N.mem i Y ↔ N.mem i (ι.j A) ∧
    ∃ z y, N.atPair (ι.j T) i z ∧ N.atPair g z y ∧ y ≠ i at c
  have eq (z) (u : N.mem z (ι.j A)) : N.app g z = interpret N I z :=
    (interprets N I z).choose_spec _ _ _ e u
  have add (i j) (m : M.atPair T i j) (u : interpret N I (ι.j j) ≠ ι.j i) : N.mem (ι.j i) Y := by
    have q := (ι.graph _ _ _).mpr m
    obtain ⟨s,t⟩ := entry_inside r b q
    exact (c _).mpr ⟨s,_,_,q,(e.map.2 _ t).2,by rw [eq _ t]; exact u⟩
  by_contra bad
  obtain ⟨i,f,min⟩ := N.laws.foundation Y (fun y => N.laws.empty_spec _ (y ▸ add _ _ l bad))
  obtain ⟨m,j,y,z,n,d⟩ := (c _).mp f
  obtain ⟨i,_,rfl⟩ := (ι.members _ _).mp m
  obtain ⟨j,_,rfl⟩ := (ι.members _ _).mp (entry_inside r b z).2
  rw [←map_at e.map n,eq _ (entry_inside r b z).2] at d
  have ih (i' j') (o : M.mem i' i) (l : M.atPair T i' j') :
      interpret N I (ι.j j') = ι.j i' :=
    Classical.byContradiction fun no => min _ ((ι.mem _ _).mpr o) (add i' j' l no)
  obtain ⟨u,u'⟩ := v i j ((ι.graph _ _ _).mp z)
  apply d
  apply N.laws.ext
  intro x
  rw [visible_members w,ι.members]
  constructor
  · rintro ⟨j',⟨p',_,w'⟩,rfl⟩
    obtain ⟨i',fi,fj⟩ := u' _ _ w'
    exact ⟨i',fi,(ih _ _ fi fj).symm⟩
  rintro ⟨i',fi,rfl⟩
  obtain ⟨j',fj,o⟩ := u _ fi
  exact ⟨j',⟨p,h,o _ k⟩,ih _ _ fi fj⟩

end IU13B1.Sparse

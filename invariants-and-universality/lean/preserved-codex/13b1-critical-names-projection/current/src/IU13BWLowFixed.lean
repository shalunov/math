import IU13BWPreservation

/-! All sets of the extension below the chosen critical point are fixed.
The source also contains the entire extension level at delta. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}

open IU13B1.Large.Emb.Eval
variable {T U Y Z : (extension A g).obj}

variable {Q : IU11121.Forcing.Order M.toSets} (C : Presentation Q) {W : Set M.obj} (w : Generic Q W)
variable {X x y p : M.obj}

theorem fixed_cover {K : (extension A g).obj}
    (v : levels M δ V) (i : Inaccessible M δ)
    (k : levels (extension A g) (check A g δ) K)
    (ik : Inaccessible M κ) (kd : M.mem κ δ)
    (m : M.Map f A.carrier b) (inj : M.InjOn f A.carrier) (bk : M.mem b κ)
    (tf : LabelFilter A g f T) :
    Covers (extension A g) T (check A g (M.app V κ)) ((extension A g).app K (check A g κ)) := by
  let e := base A g
  have o := ord_image e i.1.1
  have d := (e.mem _ _).mpr kd
  obtain ⟨V',v'⟩ := v.restrict i.1.1 kd
  obtain ⟨K',k'⟩ := k.restrict o d
  have l : (extension A g).app K (check A g κ) = (extension A g).app K' (check A g κ) :=
    k.agree k' o (below_top d) (at_top _ _)
  rw [v.agree v' i.1.1 (below_top kd) (at_top _ _),l]
  exact full_level A g ik v' m inj bk tf k'

theorem fixed_rank {J : (extension A g).obj} (t : M.isTrans H) (n : M.isTrans N)
    (e : Elementary M H N j) (sub : M.sub X H) (fix : ∀ x, M.mem x X → M.app j x = x)
    (r : Paired A g T H N j U Z J) (a : AtomicMap (extension A g) U Z J)
    (cv : Covers (extension A g) T (check A g X) Y) :
    ∀ y, (extension A g).mem y Y → (extension A g).app J y = y := by
  let i := base A g
  intro y hy
  obtain ⟨u,h,v⟩ := cv _ hy
  obtain ⟨z,m,rfl⟩ := (i.members _ _).mp h
  have k := sub _ m
  apply map_at a.1
  apply (r.2.2.2.2.2.2 _ _).mpr
  refine ⟨z,k,(val_iff (trans_image i t) ((i.mem _ _).mpr k)).mpr v,?_⟩
  apply (val_iff (trans_image i n) ((i.mem _ _).mpr (e.1.2 _ k).1)).mpr
  rwa [fix _ m]

end IU13B1.SmallNames

import IU13BWTrace

/-! The equality relation of the labelled generic quotient on a bounded
family of names is represented by a set inside the original extension. -/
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

include C in
theorem seen_bisim (x y : M.obj) : w.name x = w.name y ↔
    ∃ p ∈ W, Bisim M C.edges p x y := by
  rw [w.name_eq]
  exact exists_congr fun p => and_congr_right fun h => (match_iff C (w.valid _ h)).symm

include C in
theorem compared (tf : Same A g W T) (X : M.obj) :
    ∃ L, ∀ x y, M.mem x X → M.mem y X →
      ((extension A g).atPair L (check A g x) (check A g y) ↔ w.name x = w.name y) := by
  let E := extension A g
  let i := base A g
  obtain ⟨I,hI⟩ := M.cartesian X X
  have defn : M.D (fun s => ∃ x y, s 0 = M.ordered x y ∧ Bisim M (s 5) (s 1) x y) := by
    apply ZFCModel.D.some
    apply ZFCModel.D.some
    exact (ZFCModel.D.orderedEq M 2 1 0).both (dBisim M 7 3 1 0)
  obtain ⟨B,r⟩ := M.relate I C.carrier (M.env C.edges)
    (fun s => ∃ x y, s 0 = M.ordered x y ∧ Bisim M (s 2) (s 1) x y) defn
  change M.Rel I C.carrier B (fun z p => ∃ x y, z = M.ordered x y ∧ Bisim M C.edges p x y) at r
  obtain ⟨L,l⟩ := E.cut (i.j I) (push T (E.env (i.j B)))
    (fun s => ∃ p, E.mem p (s 1) ∧ E.atPair (s 2) (s 0) p) (by int16410)
  change ∀ z, E.mem z L ↔ E.mem z (i.j I) ∧ ∃ p, E.mem p T ∧ E.atPair (i.j B) z p at l
  refine ⟨L,fun x y hx hy => ?_⟩
  have m := (hI (M.ordered x y)).mpr ⟨x,y,hx,hy,rfl⟩
  change E.mem (E.ordered (check A g x) (check A g y)) L ↔ _
  have ord : E.ordered (check A g x) (check A g y) = i.j (M.ordered x y) := (old_ordered A g _ _).symm
  rw [ord,l,and_iff_right ((i.mem _ _).mpr m),seen_bisim C w]
  constructor
  · rintro ⟨t,ht,k⟩
    obtain ⟨p,hp,rfl⟩ := (tf t).mp ht
    obtain ⟨a,b,e,u⟩ := (r.2 _ _ m ((C.valid _).mpr (w.valid _ hp))).mp ((i.graph _ _ _).mp k)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact ⟨p,hp,u⟩
  · rintro ⟨p,hp,h⟩
    exact ⟨_,(tf _).mpr ⟨_,hp,rfl⟩,(i.graph _ _ _).mpr
      ((r.2 _ _ m ((C.valid _).mpr (w.valid _ hp))).mpr ⟨_,_,rfl,h⟩)⟩

theorem visible (tf : Same A g W T) (x y : M.obj) :
    Child (extension A g) T (check A g x) (check A g y) ↔ ∃ p ∈ W, M.atPair x y p := by
  constructor
  · rintro ⟨t,ht,k⟩
    obtain ⟨p,hp,rfl⟩ := (tf t).mp ht
    exact ⟨p,hp,((base A g).graph _ _ _).mp k⟩
  · rintro ⟨p,hp,h⟩
    exact ⟨_,(tf _).mpr ⟨_,hp,rfl⟩,((base A g).graph _ _ _).mpr h⟩

end IU13B1.SmallNames

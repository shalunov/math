import IU13BWCompare
import IU13BGmCompare

/-! Compare the ground generic quotient to values at the actual labelled
trace inside the original extension, including for nonstandard names. -/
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
theorem quotient_value (tf : Same A g W T) (tx : M.isTrans X)
    (mx : M.mem x X) (my : M.mem y X)
    (vx : Value (extension A g) T (check A g x) Y)
    (vy : Value (extension A g) T (check A g y) Z) :
    w.name x = w.name y ↔ Y = Z := by
  let E := extension A g
  let i := base A g
  have et := trans_image i tx
  obtain ⟨K,k⟩ := compared A g C w tf X
  rw [← k x y mx my]
  refine eq_by_children et ?_ ((i.mem _ _).mpr mx) ((i.mem _ _).mpr my) vx vy
  intro a ma b mb
  obtain ⟨u,hu,rfl⟩ := (i.members _ _).mp ma
  obtain ⟨v,hv,rfl⟩ := (i.members _ _).mp mb
  change E.atPair K (check A g u) (check A g v) ↔ _
  have spec (a : M.obj) (ha : M.mem a X) (t : w.Domain) :
      w.mem t (w.name a) ↔ ∃ z, M.mem z X ∧ Child E T (i.j a) (i.j z) ∧ w.name z = t := by
    rw [w.members]
    constructor
    · rintro ⟨z,p,hp,d,rfl⟩
      have l := (visible A g tf a z).mpr ⟨p,hp,d⟩
      exact ⟨z,(i.mem _ _).mp (l.inside et ((i.mem _ _).mpr ha)),l,rfl⟩
    · rintro ⟨z,_,d,rfl⟩
      obtain ⟨p,hp,r⟩ := (visible A g tf a z).mp d
      exact ⟨z,p,hp,r,rfl⟩
  refine ((k u v hu hv).trans ?_)
  constructor
  · intro eq
    constructor
    · intro z hz
      obtain ⟨c,hc,rfl⟩ := (i.members _ _).mp (hz.inside et ma)
      have m := (spec u hu _).mpr ⟨c,hc,hz,rfl⟩
      rw [eq] at m
      obtain ⟨d,hd,l,e⟩ := (spec v hv _).mp m
      exact ⟨_,l,(k c d hc hd).mpr e.symm⟩
    · intro z hz
      obtain ⟨d,hd,rfl⟩ := (i.members _ _).mp (hz.inside et mb)
      have m := (spec v hv _).mpr ⟨d,hd,hz,rfl⟩
      rw [← eq] at m
      obtain ⟨c,hc,l,e⟩ := (spec u hu _).mp m
      exact ⟨_,l,(k c d hc hd).mpr e⟩
  · rintro ⟨fwd,back⟩
    apply extensional C w
    intro t
    rw [spec u hu,spec v hv]
    constructor
    · rintro ⟨c,hc,l,rfl⟩
      obtain ⟨z,hz,m⟩ := fwd _ l
      obtain ⟨d,hd,rfl⟩ := (i.members _ _).mp (hz.inside et mb)
      exact ⟨_,hd,hz,((k _ _ hc hd).mp m).symm⟩
    · rintro ⟨d,hd,l,rfl⟩
      obtain ⟨z,hz,m⟩ := back _ l
      obtain ⟨c,hc,rfl⟩ := (i.members _ _).mp (hz.inside et ma)
      exact ⟨_,hc,hz,(k _ _ hc hd).mp m⟩

end IU13B1.SmallNames

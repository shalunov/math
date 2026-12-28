import IU4101RichWiredBank
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Rich
open IU16410 IU823FO IU4101ChartLift IU4101Chart IU4101LimitLocation
open IU4101InternalCollapse IU4102.Native IU4103 IU4101ADRecoding IU4101FrozenAncestors
open IU4101DictionaryInitial IU4101ActualRelative IU222FO.ActualRelative IU4101Fusion
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M K : Model.{u}}
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

variable {s : Setting M} {p : Real M} {A : WiringData (inner p)} {a W : (inner p).obj}


theorem Capture.parent_up (c : Capture s p A a W) {i k r m : (inner p).obj}
    (par : PhysicalParent (inner p).omega a A.L W i k r m) :
    PhysicalParent M.omega s.P.a s.L s.W ((inclusion p).i i) ((inclusion p).i k)
      ((inclusion p).i r) ((inclusion p).i m) := by
  let J := inclusion p
  obtain ⟨n,q,t,u,e,g,⟨l,la,nw,qw,sq,ni,qr⟩,ie,tk,tu,rg,um⟩ := par
  obtain ⟨b,ib,_,_,_⟩ := c.outer_row (n := ⟨n,nw⟩) la ni
  obtain ⟨d,rd,_,_,_⟩ := c.outer_row (n := ⟨q,qw⟩) la qr
  have tk' := ((c.slot (n := ⟨n,nw⟩) la ni ie ib).mp tk).2.2
  have um' := ((c.slot (n := ⟨q,qw⟩) la qr rg rd).mp um).2.2
  exact ⟨J.i n,J.i q,J.i t,J.i u,b,d,⟨J.i l,c.rank la,(J.number ⟨n,nw⟩).ok,
    (J.number ⟨q,qw⟩).ok,(J.initial.succAbs _ _).mpr sq,c.rel ni,c.rel qr⟩,
    ib,tk',past_up J tu,rd,um'⟩

/-- Only the stem and child address need to be pulled back. The
uniqueness of the outer physical parent determines its last slot. -/
theorem Capture.parent_down (c : Capture s p A a W) {i k r m : (inner p).obj}
    (kw : k ∈ (inner p).omega)
    (par : PhysicalParent M.omega s.P.a s.L s.W ((inclusion p).i i) ((inclusion p).i k)
      ((inclusion p).i r) ((inclusion p).i m)) :
    PhysicalParent (inner p).omega a A.L W i k r m := by
  let J := inclusion p
  obtain ⟨n,q,_,_,_,_,⟨l,la,nw,qw,sq,ni,qr⟩,_⟩ := id par
  obtain ⟨u,ua,ul⟩ := (J.initial.down a l).mp (c.height.symm ▸ la)
  obtain ⟨v,vw,vn⟩ := (J.initial.down (inner p).omega n).mp (J.omega.symm ▸ nw)
  obtain ⟨b,bw,bq⟩ := (J.initial.down (inner p).omega q).mp (J.omega.symm ▸ qw)
  subst l
  subst n
  subst q
  have vi := (J.initial.relAbs A.L u v i).mp (c.wired.ladder.symm ▸ ni)
  have br := (J.initial.relAbs A.L u b r).mp (c.wired.ladder.symm ▸ qr)
  obtain ⟨d,kd⟩ := physicalParentAtChild (inner_zf p) (innerOmega p) c.bank ua vw bw
    ((J.initial.succAbs b v).mp sq) vi br kw
  have eq := physicalParentUnique s.P.H s.trees.nats s.trees.ladders s.trees.spaced
    s.trees.words (c.parent_up kd) par
  exact J.initial.one d m eq.2 ▸ kd

theorem Capture.parent (c : Capture s p A a W) {i j r : (inner p).obj}
    (ia : i ∈ a) (sj : IU4102.succ j i) (ri : r ∈ i) (k m : N (inner p)) :
    Ancestry A i k r m ↔ PhysicalParent (inner p).omega a A.L W i k.v r m.v := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  have plane := plane_at s (c.rank ia) (((inclusion p).initial.succAbs j i).mpr sj)
  exact (ancestry_abs s c.wired (c.rank ia) ri k m).trans
    ((diag.parents _ _ _ _ _ plane).trans ⟨c.parent_down k.ok,c.parent_up⟩)

theorem Capture.layout (c : Capture s p A a W) : Layout A a W :=
  ⟨inner_zf p,innerOmega p,c.ord,c.ladder,c.space,c.bank,
    fun _ _ _ => c.parent,fun _ _ => c.branch⟩

/-- Actual designated original chart. The internal physical word bank
is recovered from its captured branch bits, without a choice of a new
word enumeration or a stronger pin. -/
theorem wired_layout {b c T E L O : M.obj} (π : PresentationIn s p b c T E L O)
    (wire : Wired s p A) :
    A.L = π.H.L ∧ ∃ W, Layout A π.H.a W := by
  have eq := (inclusion p).initial.one _ _ (wire.ladder.trans π.H.steps.symm)
  obtain ⟨W,book⟩ := book_exists (inner_zf p) (innerOmega p) A π.H.a
  have cap : Capture s p A π.H.a W :=
    ⟨wire,π.H.height,π.H.ord,eq.symm ▸ π.H.ladder,book⟩
  exact ⟨eq,W,cap.layout⟩

#print axioms wired_layout
end IU4101Rich

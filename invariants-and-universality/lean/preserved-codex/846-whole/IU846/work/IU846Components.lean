import IU846Reflection
import IU841Finite

/-! The numerical statement below works for any finite components
absolutely continuous with respect to the three laws. There is no
assumption about missing mass, best competitors or scores. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
namespace IU846
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K N P Q R L T A B W X Y S a b e : M}

structure Components (d : Data M) (N P Q K W X Y S a b : M) : Prop where
  first : d.finite W
  second : d.finite X
  third : d.finite Y
  pair : d.finite S
  baseAC : d.ac N W
  leftAC : d.ac P X
  rightAC : d.ac Q Y
  leftMass : ap X d.Y a
  rightMass : ap Y d.Y b
  pairSum : d.plusLaw X Y S
  total : d.plusLaw W S K

theorem sumNull (h : d.Inputs K) (ls : d.finite S)
    (add : d.plusLaw X Y S) (ay : sub A d.Y)
    (xz : ap X A d.O) (yz : ap Y A d.O) : ap S A d.O := by
  obtain ⟨v,_,sv⟩ := ls.val ay
  exact plusUnique h (add _ _ _ _ xz yz sv) (plusZero h h.zero) ▸ sv

theorem Components.absolute (c : Components d N P Q K W X Y S a b)
    (h : d.Inputs K) (pn : d.prob d.Y N) : jointlyAC d N P Q K := by
  intro D nz pz qz
  have dy := (apTyped pn.1.1.1 nz).1
  exact sumNull h h.prior.1 c.total dy (c.baseAC _ nz)
    (sumNull h c.pair c.pairSum dy (c.leftAC _ pz) (c.rightAC _ qz))

theorem fullTransfer (h : d.Inputs K) (pp : d.prob d.Y P)
    (lx : d.finite X) (ac : d.ac P X) (xa : ap X d.Y a)
    (ay : sub A d.Y) (pa : ap P A d.I) : ap X A a := by
  obtain ⟨W,w⟩ := difference h d.Y A
  have wy : sub W d.Y := fun _ z => ((w _).mp z).1
  have wz := fullEq (finiteOps h) pp pa W wy (fun _ z => ((w _).mp z).2) (regularity h)
  obtain ⟨t,_,xt⟩ := lx.val ay
  have eq := (finiteOps h).sameMass _ lx _ _ _ _ xt xa ⟨W,ac _ wz,by
    intro y ne
    apply (w y).mpr
    have na : ¬ E y A := fun e => ne ⟨fun _ => ay _ e,fun _ => e⟩
    exact ⟨Classical.byContradiction (fun ny =>
      ne ⟨fun e => ay _ e,fun e => (ny e).elim⟩),na⟩⟩
  exact eq ▸ xt

theorem Components.rowValue (c : Components d N P Q K W X Y S a b) (h : d.Inputs K)
    (pp : d.prob d.Y P) (pq : d.prob d.Y Q)
    (sa : separating d N P Q A) (ke : ap K A e) : d.plus a b e := by
  have xa := fullTransfer h pp c.second c.leftAC c.leftMass sa.1 sa.2.2.1
  have yb := fullTransfer h pq c.third c.rightAC c.rightMass sa.1 sa.2.2.2
  obtain ⟨v,nv,sv⟩ := c.pair.val sa.1
  have ev := plusUnique h (c.total _ _ _ _ (c.baseAC _ sa.2.1) sv ke) (plusZero h nv)
  exact ev.symm ▸ c.pairSum _ _ _ _ xa yb sv

theorem Components.restriction (c : Components d N P Q K W X Y S a b) (h : d.Inputs K)
    (pp : d.prob d.Y P) (pq : d.prob d.Y Q)
    (sa : separating d N P Q A) : Data.restrictOff K W A := by
  intro D v dv
  obtain ⟨B,sb⟩ := difference h D A
  have by' : sub B d.Y := fun _ e => (apTyped c.first.1.1 dv).1 _ ((sb _).mp e).1
  have dis : ∀ y, E y B → ¬ E y A := fun _ e => ((sb _).mp e).2
  have sz := sumNull h c.pair c.pairSum by'
    (c.leftAC _ (fullEq (finiteOps h) pp sa.2.2.1 _ by' dis (regularity h)))
    (c.rightAC _ (fullEq (finiteOps h) pq sa.2.2.2 _ by' dis (regularity h)))
  obtain ⟨w,_,bw⟩ := c.first.val by'
  have vw := (finiteOps h).sameMass _ c.first _ _ _ _ dv bw ⟨A,c.baseAC _ sa.2.1,by
    intro y ne
    exact Classical.byContradiction (fun na =>
      ne ⟨fun e => (sb _).mpr ⟨e,na⟩,fun e => ((sb _).mp e).1⟩)⟩
  subst w
  obtain ⟨k,_,bk⟩ := Data.finite.val (d := d) h.prior.1 by'
  have kv := plusUnique h (swapAdd h (c.total _ _ _ _ bw sz bk))
    (plusZero h (apTyped c.first.1.1 dv).2)
  exact ⟨B,sb,kv ▸ bk⟩

theorem restrictionUnique (h : d.Inputs K) (lw : d.finite W) (lr : d.finite R)
    (ow : Data.restrictOff K W A) (or' : Data.restrictOff K R A) : W = R := by
  have agree {B u v : M} (bu : ap W B u) (bv : ap R B v) : u = v := by
    obtain ⟨C,hc,cu⟩ := ow _ _ bu
    obtain ⟨D,hd,dv⟩ := or' _ _ bv
    obtain rfl := h.zf.unique hc hd
    exact apUnique h.prior.1.1 cu dv
  apply graphExt h.zf lw.1.1 lr.1.1
  intro B u
  constructor
  · intro wu
    obtain ⟨v,_,rv⟩ := lr.val (apTyped lw.1.1 wu).1
    exact (agree wu rv).symm ▸ rv
  · intro ru
    obtain ⟨v,_,wv⟩ := lw.val (apTyped lr.1.1 ru).1
    exact agree wv ru ▸ wv

end IU846

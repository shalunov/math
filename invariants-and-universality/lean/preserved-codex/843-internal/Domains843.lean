import Turns843
import Dyadic843
import IU844PosPart
open IU844
noncomputable section
namespace IU843FO
universe u
variable {V : Type u} [L.Structure V] {z w D C c f g Y q p m : V}
attribute [local instance] donorStructure
set_option maxHeartbeats 4200000
set_option maxRecDepth 7400

theorem graph_borel (Lk : Bridge z w) (c : V) : ∃ D, Borel w c D := by
  obtain ⟨P,hp⟩ := Lk.zf.power c
  obtain ⟨D,hD⟩ := Lk.zf.sep (fun U => ∀ E, SigmaAlgebra w c E →
    (∀ A, OpenSet w c A → A ∈ᵐ E) → U ∈ᵐ E) P (by
      unfold SigmaAlgebra Diff IU844.Sub SeqUnion
      repeat' first | apply FO.openSet | apply FO.maps | in_step)
  refine ⟨D,⟨(hD c).2 ⟨(hp c).2 (IU844.Sub.refl _),fun E e _ => e.1⟩,
    fun U u => (hp U).1 ((hD U).1 u).1,?_,?_⟩,?_,?_⟩
  · intro U u
    obtain ⟨B,db,bp⟩ := (Lk.full hp).2.2.1 U ((hD U).1 u).1
    refine ⟨B,db,(hD B).2 ⟨bp,?_⟩⟩
    intro E e op
    obtain ⟨A,da,ea⟩ := e.2.2.1 U (((hD U).1 u).2 E e op)
    exact Lk.zf.ext A B (fun x => (da x).trans (db x).symm) ▸ ea
  · intro f mf
    obtain ⟨U,seq,up⟩ := (Lk.full hp).2.2.2 f (mf.widen fun A h => ((hD A).1 h).1)
    refine ⟨U,seq,(hD U).2 ⟨up,?_⟩⟩
    intro E e op
    obtain ⟨A,sa,ea⟩ := e.2.2.2 f (mf.widen fun A h => ((hD A).1 h).2 E e op)
    exact Lk.zf.ext A U (fun x => (sa x).trans (seq x).symm) ▸ ea
  · exact fun U u => (hD U).2 ⟨(hp U).2 u.1,fun _ _ e => e U u⟩
  · exact fun E e op U u => ((hD U).1 u).2 E e op

theorem full_probability (Lk : Bridge z w) (pr : IU842.prob z w (IU842.allY Y) Y m) :
    FullProbability w Y m := by
  obtain ⟨lm,v,ov,yv⟩ := pr
  exact ⟨Lk.fullLaw lm,v,yv,(Lk.unit (Lk.real.2 ov.1)).2 ov⟩

theorem quotient_iso (Lk : Bridge z w) (iso : CantorIso w C c f g)
    (mq : IU844.Maps q C Y) (hc : IU842.ontoCount w Y q) :
    ∃ p, QuotIso w C c Y p f g q := by
  have zf := Lk.zf
  obtain ⟨p,mp,comp⟩ := iso.enc.compose mq zf
  have eq (x y a : V) (xy : App f x y) : App q x a ↔ App p y a := by
    refine ⟨comp y x a ((iso.inv _ _).1 xy),?_⟩
    intro ya
    obtain ⟨b,xb⟩ := mq.1.total (iso.dec.1.domain xy)
    exact mp.1.unique (comp _ _ _ ((iso.inv _ _).1 xy) xb) ya ▸ xb
  refine ⟨p,iso,⟨⟨mp,?_⟩,?_⟩,mq,fun x y a xy => (eq _ _ _ xy).2⟩
  · intro a ay
    obtain ⟨x,xa⟩ := (hc a ay).1
    obtain ⟨y,xy⟩ := iso.dec.1.total (mq.1.domain xa)
    exact ⟨y,mp.1.domain ((eq _ _ _ xy).1 xa),(eq _ _ _ xy).1 xa⟩
  intro a ay
  obtain ⟨⟨x,xa⟩,k,mk,inj⟩ := hc a ay
  let R := fun i y => App k y i ∨ (y = x ∧ ¬∃ b, App k b i)
  have ir : Internal₂ R := by
    intro α i y hi hy
    unfold R
    inside
  obtain ⟨t,gt,et⟩ := zf.graphOf R w ir (by
    intro i _
    by_cases ex : ∃ y, App k y i
    · obtain ⟨y,yi⟩ := ex
      exact ⟨y,.inl yi,fun b hb => inj b y i (hb.resolve_right fun v => v.2 ⟨y,yi⟩) yi⟩
    exact ⟨x,.inr ⟨rfl,ex⟩,fun b hb => (hb.resolve_left fun v => ex ⟨b,v⟩).1⟩)
  have fiber (i y) (iy : App t i y) : App q y a := by
    rcases ((et i y).1 iy).2 with h|⟨rfl,_⟩
    · exact (mk.typed h).1
    exact xa
  have mt : IU844.Maps t w C := ⟨gt,fun i y _ iy => mq.1.domain (fiber _ _ iy)⟩
  obtain ⟨u,mu,pu⟩ := mt.compose iso.dec zf
  refine ⟨u,mu,?_⟩
  intro y yc
  obtain ⟨b,yb⟩ := iso.enc.1.total yc
  have by' := (iso.inv _ _).2 yb
  rw [← eq _ _ _ by']
  constructor
  · intro ba
    obtain ⟨i,bi⟩ := mk.val ba
    have iw := (mk.typed bi).2
    exact ⟨i,iw,pu _ _ _ ((et i b).2 ⟨iw,.inl bi⟩) by'⟩
  rintro ⟨i,iw,iy⟩
  obtain ⟨v,iv⟩ := gt.total iw
  obtain ⟨d,vd⟩ := iso.dec.1.total (mt.2 i v iw iv)
  obtain rfl := mu.1.unique (pu _ _ _ iv vd) iy
  obtain rfl := iso.enc.1.unique ((iso.inv _ _).1 vd) yb
  exact fiber _ _ iv

theorem return_rep (Lk : Bridge z w) (Q : QuotIso w C c Y p f g q)
    (rm : Represented w c Y p m) : IU842.rep z w C Y q m := by
  obtain ⟨⟨P,pow,lm⟩,ρ,⟨D,bor,lr⟩,hr⟩ := rm
  obtain ⟨E,dom,gen⟩ := Lk.sigma C
  obtain ⟨ν,lv,push⟩ := (Q.encMap Lk.zf bor gen).push Lk.zf gen.1 lr
  refine ⟨(Lk.law (P:=IU842.allY Y) lm.1 pow).1 lm,ν,(Lk.law gen.1 dom).1 lv,?_⟩
  intro B r br
  obtain ⟨A,v,pa,bv,U,T,ua,at',uv,tv⟩ := hr B ((pow B).1 (lm.2.1.domain br))
  obtain rfl := lm.2.1.unique bv br
  have transfer (X) (xv : App ρ X v) : ∃ B, Preimage f X B ∧ App ν B v := by
    obtain ⟨B,pb⟩ := Lk.zf.preimage Q.dec.1 X
    have bd := (Q.decMap Lk.zf bor gen).2 _ _ (lr.2.1.domain xv) pb
    have pre : Preimage g B X := by
      intro y
      constructor
      · intro yx
        obtain ⟨x,yx'⟩ := Q.enc.1.total (bor.1.2.1 X (lr.2.1.domain xv) y yx)
        exact ⟨x,(pb x).2 ⟨y,yx,(Q.inv x y).2 yx'⟩,yx'⟩
      · rintro ⟨x,xb,yx⟩
        exact (pb.iff_of_app Q.dec ((Q.inv _ _).2 yx)).1 xb
    exact ⟨B,pb,(push.2 _ _ _ bd pre).2 xv⟩
  obtain ⟨L,pl,lv⟩ := transfer _ uv
  obtain ⟨H,ph,hv⟩ := transfer _ tv
  refine ⟨L,H,lv,hv,?_⟩
  intro x y xy
  obtain ⟨a,xa⟩ := Q.dec.1.total (Q.newmap.1.domain xy)
  have e := pa.iff_of_app Q.quotient.1.1 (Q.reverse xa xy)
  exact ⟨fun h => e.mp (ua a ((pl.iff_of_app Q.dec xa).1 h)),
    fun h => (ph.iff_of_app Q.dec xa).2 (at' a (e.mpr h))⟩
end IU843FO

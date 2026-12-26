import CoinIso843
open IU842
noncomputable section
namespace IU843FO
universe u
set_option maxRecDepth 6700
set_option maxHeartbeats 4300000
section
variable {V : Type u} [S : L.Structure V] {z w X c f T I U A : V}

def BackSquare (X f U A : V) :=
  rel A (members X) (members X) ∧ ∀ x y, G A x y ↔
    ∃ r t, G f x r ∧ G f y t ∧ G U r t

theorem square_exists (Z : ZF z w) (mf : fn f (members X) (members c)) (U : V) :
    ∃! A, BackSquare X f U A := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨A,ra,hA⟩ := Z.relSet X X (fun x y => ∃ r t, G f x r ∧ G f y t ∧ G U r t) (by fm)
  have ha : BackSquare X f U A := by
    refine ⟨ra,fun x y => (hA x y).trans ?_⟩
    exact ⟨fun t => t.2.2,fun ⟨r,t,xr,yt,h⟩ =>
      ⟨(mf.typed xr).1,(mf.typed yt).1,r,t,xr,yt,h⟩⟩
  exact ⟨A,ha,fun B hb => Z.antisymm
    (Z.relSub hb.1 (fun x y t => (ha.2 x y).mpr ((hb.2 x y).mp t)))
    (Z.relSub ha.1 (fun x y t => (hb.2 x y).mpr ((ha.2 x y).mp t)))⟩

theorem square_eval {x y r t : V} (mf : fn f (members X) (members c))
    (sq : BackSquare X f U A) (xr : G f x r) (yt : G f y t) :
    G A x y ↔ G U r t := by
  refine (sq.2 x y).trans ⟨?_,fun u => ⟨r,t,xr,yt,u⟩⟩
  rintro ⟨s,b,xs,yb,u⟩
  rwa [mf.unique xs xr (mf.typed xr).1,mf.unique yb yt (mf.typed yt).1] at u

theorem pull_tests (Z : ZF z w) (mf : fn f (members X) (members c))
    (ft : ∀ i, e i I → ∃! U, G T i U) :
    ∃ F, fn F (members I) (fun A => ∃ i U, e i I ∧ G T i U ∧ BackSquare X f U A) ∧
      ∀ i A, G F i A ↔ e i I ∧ ∃ U, G T i U ∧ BackSquare X f U A := by
  have : Nonempty V := ⟨z⟩
  apply Z.assign I (fun i A => ∃ U, G T i U ∧ BackSquare X f U A) (by fm)
  · intro i hi
    obtain ⟨U,iu,hu⟩ := ft i hi
    obtain ⟨A,ha,ua⟩ := square_exists Z mf U
    refine ⟨A,⟨U,iu,ha⟩,?_⟩
    rintro B ⟨V,iv,hb⟩
    obtain rfl := hu V iv
    exact ua B hb
  · exact fun i A hi h => ⟨i,h.choose,hi,h.choose_spec⟩
end

open IU844 (App CantorIso Fair Preimage Test)
variable {M : IU823FO.Model.{u}} {c f g coin m T U A : M.obj}

theorem square_open (iso : CantorIso M.omega (C M) c f g)
    (sq : BackSquare (C M) f U A) (op : IU844.OpenSquare M.omega c U) :
    SquareOpen M A := by
  have mf : fn f (members (C M)) (members c) := iso.dec.fn (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  constructor
  · intro p hp
    obtain ⟨x,y,hx,hy,o⟩ := sq.1 _ hp
    exact ⟨x,y,hx,hy,(op842 _ _ _).mp o⟩
  intro x y xy
  have a := (edge842 _ _ _).mpr xy
  obtain ⟨r,t,xr,yt,rt⟩ := (sq.2 _ _).mp a
  obtain ⟨i,j,hi,hj,h⟩ := op.2 _ _ (mf.typed xr).2 (mf.typed yt).2 rt
  obtain ⟨k,hk,ik,jk⟩ := (host M).upper (sameOmega M) hi hj
  refine ⟨⟨k,hk⟩,?_⟩
  intro u v hu hv xu yv
  obtain ⟨s,us⟩ := mf.val hu
  obtain ⟨b,vb⟩ := mf.val hv
  exact (edge842 _ _ _).mp ((square_eval mf sq us vb).mpr (h s b (mf.typed us).2
    (mf.typed vb).2 ((iso.prefixEq _ _ _ _ _ xr us hi).1 (xu.restrict ik))
    ((iso.prefixEq _ _ _ _ _ yt vb hj).1 (yv.restrict jk))))

theorem test_pull (iso : CantorIso M.omega (C M) c f g) (hm : Coin M m)
    (link : CoinLink M m c f coin) (ht : Test M.omega c coin T) :
    ∃ F, RawTest M m F ∧ ∀ x y r t, App f x r → App f y t →
      ((∀ i A, G F i A → G A x y) ↔ ∀ i U, App T i U → App U r t) := by
  obtain ⟨I,hI,gt,levels⟩ := ht
  let Lk := bridge M
  let Z := sameZF M
  have mf : fn f (members (C M)) (members c) := iso.dec.fn (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  obtain ⟨F,hF,read⟩ := pull_tests Z mf (T:=T) (I:=I) gt.2
  refine ⟨F,⟨?_,?_⟩,?_⟩
  · apply fn.dom (hF.toRange (E:=SquareOpen M) ?_)
    · intro i
      exact (hI i |>.trans (and_congr_right fun _ => Lk.nonempty)).symm
    · rintro A ⟨i,U,hi,iu,sq⟩
      exact square_open iso sq (levels i U hi iu).1
  · intro i A ia y hy
    obtain ⟨hi,U,iu,sq⟩ := (read _ _).mp ia
    obtain ⟨t,yt⟩ := mf.val hy
    obtain ⟨H,a,d,hh,ca,dy,le⟩ := (levels _ _ hi iu).2 t (mf.typed yt).2
    obtain ⟨B,pre⟩ := Lk.zf.preimage iso.dec.1 H
    have mb := link.2.1 _ _ _ ca pre
    refine ⟨B,?_,?_⟩
    · intro x
      constructor
      · intro xb
        obtain ⟨r,rh,xr⟩ := (pre x).1 xb
        exact (edge842 _ _ _).mp ((square_eval mf sq xr yt).mpr ((hh r).1 rh).2)
      · intro ax
        obtain ⟨r,t',xr,yt',rt⟩ := (sq.2 _ _).mp ((edge842 _ _ _).mpr ax)
        obtain rfl := mf.unique yt' yt hy
        exact (pre x).2 ⟨r,(hh r).2 ⟨(mf.typed xr).2,rt⟩,xr⟩
    · change sub (mass Z m B).val (Mass.real (fraction 1 i)).val
      rw [Z.valMass hm.1.1 mb,← dy.unique (dyadic844 i) Lk.zf Lk.hw]
      exact le
  · intro x y r t xr yt
    constructor
    · intro all i U iu
      obtain ⟨A,ia⟩ := hF.val (gt.domain iu)
      obtain ⟨_,V,iv,sq⟩ := (read i A).mp ia
      obtain rfl := gt.unique iu iv
      exact (square_eval mf sq xr yt).mp (all _ _ ia)
    · intro all i A ia
      obtain ⟨_,U,iu,sq⟩ := (read i A).mp ia
      exact (square_eval mf sq xr yt).mpr (all i U iu)
end IU843FO

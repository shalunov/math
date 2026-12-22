module
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Convex.Contractible
public import WeightedDeckBank16
public import WeightedPreparedCover16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
def half (h:ℝ):Set ℂ:={z | z.re<h}
theorem half_open (h:ℝ):IsOpen (half h):=isOpen_lt Complex.continuous_re continuous_const
def halfAnchor (h:ℝ):half h:=⟨((h-1:ℝ):ℂ),by change h-1<h;linarith⟩
instance (h:ℝ):ContractibleSpace (half h):=(convex_halfSpace_re_lt h).contractibleSpace ⟨(halfAnchor h).val,(halfAnchor h).2⟩
instance (h:ℝ):LocallyPathConnectedSpace (half h):=(half_open h).locallyPathConnectedSpace
def clockMap (b:ℂ)(h:ℝ):C(half h,punctDisc b (Real.exp h)) where
  toFun w:=⟨b+Complex.exp w.val,by
    constructor
    · change dist (b+Complex.exp w.val) b < _
      rw [dist_eq_norm,add_sub_cancel_left,Complex.norm_exp]
      exact Real.exp_lt_exp.mpr w.property
    · simpa [Set.mem_singleton_iff] using Complex.exp_ne_zero w.val⟩
  continuous_toFun:= (continuous_const.add (Complex.continuous_exp.comp continuous_subtype_val)).subtype_mk _
def turn:ℂ:=2*Real.pi*Complex.I
@[simp] theorem turn_re : turn.re=0:=by simp [turn,Complex.mul_re]
def shift (h:ℝ):half h ≃ₜ half h where
  toFun w:=⟨w.val+turn,by change ↑w.val.re+turn.re<h;simpa only [turn_re,add_zero,sub_zero] using (show w.val.re<h from w.2)⟩
  invFun w:=⟨w.val-turn,by change w.val.re-turn.re<h;simpa only [turn_re,add_zero,sub_zero] using (show w.val.re<h from w.2)⟩
  left_inv w:=by apply Subtype.ext;exact add_sub_cancel_right _ _
  right_inv w:=by apply Subtype.ext;change w.val-turn+turn=w.val;abel
  continuous_toFun:=(continuous_subtype_val.add continuous_const).subtype_mk _
  continuous_invFun:=(continuous_subtype_val.sub continuous_const).subtype_mk _
theorem shift_clock (b:ℂ)(h:ℝ)(x:half h):clockMap b h (shift h x)=clockMap b h x:=by
  apply Subtype.ext;change b+Complex.exp (x.val+turn)=_
  rw [show Complex.exp (x.val+turn)=Complex.exp x.val from Complex.exp_periodic _];rfl
theorem shift_pow (h:ℝ)(n:ℕ)(x:half h):((shift h)^[n] x).val=x.val+(n:ℂ)*turn:=by
  induction n generalizing x with
  | zero=>simp
  | succ n ih=>
    rw [Function.iterate_succ_apply,ih]
    change (x.val+turn)+n*turn=x.val+((n+1:ℕ):ℂ)*turn
    push_cast;ring
def fibreRoots {X:Type*}(S:X→Finset ℂ)(w:X):{e:GraphSpace S // graphProj S e=w} ≃ (S w) where
  toFun e:=⟨e.val.val.2,by have m:=e.val.2;change e.val.val.2∈S (graphProj S e.val) at m;rw [e.2] at m;exact m⟩
  invFun y:=⟨⟨(w,y.val),y.2⟩,rfl⟩
  left_inv e:=by rcases e with ⟨⟨⟨w₀,z⟩,hz⟩,rfl⟩;rfl
  right_inv y:=rfl
/-- On the true logarithmic parameter, evaluation is bijective onto all physical
roots at each fibre and the deck operation has finite order. -/
abbrev clockLifts (b:ℂ)(h:ℝ)(S:punctDisc b (Real.exp h)→Finset ℂ):=
  LiftBank (graphProj S) (clockMap b h)
def readLift {b:ℂ}{h:ℝ}{S:punctDisc b (Real.exp h)→Finset ℂ}(g:clockLifts b h S)(x:half h):ℂ:=(g.val x).val.2
def readEquiv {b:ℂ}{h:ℝ}{S:punctDisc b (Real.exp h)→Finset ℂ}(cover:IsCoveringMap (graphProj S))(x:half h):
    clockLifts b h S ≃ (S (clockMap b h x)):=(evalEquiv cover _ x).trans (fibreRoots _ _)
theorem readEquiv_val {b:ℂ}{h:ℝ}{S:punctDisc b (Real.exp h)→Finset ℂ}(cover:IsCoveringMap (graphProj S))(x:half h)(g:clockLifts b h S):
    (readEquiv cover x g).val=readLift g x:=rfl
theorem readLift_cont {b:ℂ}{h:ℝ}{S:punctDisc b (Real.exp h)→Finset ℂ}(g:clockLifts b h S):
    Continuous (readLift g):=continuous_snd.comp (continuous_subtype_val.comp g.val.continuous)
end EAC.ResultI.Weighted15.Divisor16
end

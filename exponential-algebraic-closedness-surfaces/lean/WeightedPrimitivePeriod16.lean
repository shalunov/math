module
public import WeightedLiftAnalytic16
public import Mathlib.Dynamics.PeriodicPts.Lemmas
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
variable {b:ℂ}{h:ℝ}{S:punctDisc b (Real.exp h)→Finset ℂ}
def rootTurn (b:ℂ)(h:ℝ)(S:punctDisc b (Real.exp h)→Finset ℂ):Equiv.Perm (clockLifts b h S):=
  deckPull (shift h) (shift_clock b h)
def ramification (g:clockLifts b h S):ℕ:=minimalPeriod (rootTurn b h S) g
theorem positive_ramification (cover:IsCoveringMap (graphProj S))(g:clockLifts b h S):0<ramification g:=by
  letI : Finite (clockLifts b h S):=Finite.of_equiv _ (readEquiv cover (halfAnchor h)).symm
  exact minimalPeriod_pos_of_mem_periodicPts ((rootTurn b h S).injective.mem_periodicPts g)
def shiftInt (h:ℝ)(n:ℤ)(w:half h):half h:=⟨w.val+(n:ℂ)*turn,by
  change (w.val+(n:ℂ)*turn).re<h;simp only [add_re,mul_re,intCast_re,turn_re,mul_zero,intCast_im,zero_mul,sub_self,add_zero];exact w.2⟩
theorem read_nat (n:ℕ)(g:clockLifts b h S)(x:half h):
    readLift ((rootTurn b h S^n) g) x=readLift g (shiftInt h n x):=by
  have eq:=deckPull_pow (shift h) (shift_clock b h) g n x
  have ix:(shift h)^[n] x=shiftInt h (n:ℤ) x:=by apply Subtype.ext;simpa [shiftInt] using shift_pow h n x
  rw [ix] at eq;exact congrArg (fun p:GraphSpace S=>p.val.2) eq
theorem read_int (n:ℤ)(g:clockLifts b h S)(x:half h):
    readLift ((rootTurn b h S^n) g) x=readLift g (shiftInt h n x):=by
  cases n with
  | ofNat i=>exact read_nat i g x
  | negSucc i=>
    let τ:=(rootTurn b h S)^(i+1)
    have ref:=read_nat (i+1) (τ⁻¹ g) (shiftInt h (.negSucc i) x)
    change readLift (τ (τ⁻¹ g)) _ = _ at ref
    have cle:τ (τ⁻¹ g)=g:=τ.apply_symm_apply g
    have id:shiftInt h (↑(i+1):ℤ) (shiftInt h (.negSucc i) x)=x:=by
      apply Subtype.ext;simp [shiftInt,Int.negSucc_eq];ring
    rw [cle,id] at ref;rw [zpow_negSucc];exact ref.symm
theorem shift_stabilizer (cover:IsCoveringMap (graphProj S))(g:clockLifts b h S)(x:half h)(n:ℤ):
    readLift g (shiftInt h n x)=readLift g x ↔ (ramification g:ℤ)∣n:=by
  rw [←read_int]
  have eq:readLift ((rootTurn b h S^n) g) x=readLift g x ↔ ((rootTurn b h S)^n) g=g:=by
    constructor
    · intro e;apply (readEquiv cover x).injective;exact Subtype.ext e
    · intro e;rw [e]
  rw [eq];exact MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a:=rootTurn b h S) (b:=g) (n:=n)
theorem primitive_period (cover:IsCoveringMap (graphProj S))(g:clockLifts b h S):
    Periodic (extended (readLift g)) ((ramification g:ℂ)*turn):=by
  intro z
  have r:((ramification g:ℂ)*turn).re=0:=by simp [Complex.mul_re]
  by_cases hz:z∈half h
  · have in':z+(ramification g:ℂ)*turn∈half h:=by change _+((ramification g:ℂ)*turn).re<h;rw [r,add_zero];exact hz
    simp only [extended,dif_pos hz,dif_pos in']
    have eq:=(shift_stabilizer cover g ⟨z,hz⟩ (ramification g)).mpr (dvd_refl _)
    simpa [shiftInt] using eq
  · have out:z+(ramification g:ℂ)*turn∉half h:=by change ¬ z.re+((ramification g:ℂ)*turn).re<h;rw [r,add_zero];exact hz
    simp only [extended,dif_neg hz,dif_neg out]
end EAC.ResultI.Weighted15.Divisor16
end

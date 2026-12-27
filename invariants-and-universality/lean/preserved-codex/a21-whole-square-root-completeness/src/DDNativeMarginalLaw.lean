import DDNativeMarginal
import DDNativeDeepVariance
import Mathlib.Tactic.FieldSimp

noncomputable section
open Function Equiv
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration Native

variable (T : Trees) (e : Tolerances) {n : Nat}

abbrev MargOrder (T : Trees) (e : Tolerances) (n : Nat) :=
  PhaseIx T e n × Stripe T e n × Fin (DualGauge.copies T e n-4) ×
    PhaseIx T e n × Site T e n

def marginalReorder : MargOrder T e n ≃ Marginal T e n where
  toFun := fun ⟨m,d,k,r,z⟩ => ⟨m,d,z,k,r⟩
  invFun := fun ⟨m,d,z,k,r⟩ => ⟨m,d,k,r,z⟩
  left_inv := by rintro ⟨m,d,k,r,z⟩; rfl
  right_inv := by rintro ⟨m,d,z,k,r⟩; rfl

theorem marginal_law (j : Row T (n+1)) (F : State T e n → ℝ) :
    mean (fun x => F (marginalState T e j x)) = mean F := by
  let a := angleAt T e n
  let : Nonempty (PhaseIx T e n) := ⟨⟨0,a.pos⟩⟩
  let : Nonempty (Stripe T e n) := ⟨⟨0,Nat.mul_pos (Nat.pow_pos (by decide)) a.pos⟩⟩
  let : Nonempty (Fin (DualGauge.copies T e n-4)) :=
    ⟨⟨0,by have h := enough_turns T e (n:=n); omega⟩⟩
  change av (fun x => F (marginalState T e j x)) = av F
  rw [← av_equiv (marginalReorder T e),av_pair]
  apply Eq.trans (av_congr (fun m => ?_)) (av_const _)
  rw [av_pair]
  apply Eq.trans (av_congr (fun d => ?_)) (av_const _)
  rw [av_pair]
  apply Eq.trans (av_congr (fun k => ?_)) (av_const _)
  rw [av_pair]
  exact stripe_av T e j m d F

abbrev DeepMarginal (T : Trees) (e : Tolerances) (n d : Nat) :=
  CopyTrail T e (n+1) d × Marginal T e n

def deepMargState (d : Nat) (j : Row T ((n+1)+d)) (x : DeepMarginal T e n d) : State T e n :=
  marginalState T e (throughTrail T e (n+1) d j x.1).1 x.2

def deepMargTick (d : Nat) (x : DeepMarginal T e n d) : DeeperRowIx T e n d :=
  trailIndex T e (n+1) d (x.1, Fin.cast (next_width_eq_parent T e n).symm (marginalTick T e x.2))

theorem deepMargTick_injective (d : Nat) : Injective (deepMargTick T e (n:=n) d) := by
  intro x y h
  have h := trailIndex_injective T e (n+1) d h
  apply Prod.ext
  · have hh := congrArg Prod.fst h
    exact hh
  · apply marginalTick_injective T e
    have hh := congrArg Fin.val (congrArg Prod.snd h)
    exact Fin.ext hh

theorem deep_marginal_window (d : Nat) (j : Row T ((n+1)+d)) (x : DeepMarginal T e n d)
    {t : Int} (ht : -(widthAt T e n:Int) ≤ t) (ht' : t ≤ widthAt T e n) :
    deepParentObs T e d j (deepMargTick T e d x) t = stateTape T e (deepMargState T e d j x) t := by
  let p := throughTrail T e (n+1) d j x.1
  let u := (marginalTick T e x.2).val
  have hv : (deepMargTick T e d x).val = p.2.beginAt+u :=
    trailIndex_position T e (n+1) d j x.1 (Fin.cast (next_width_eq_parent T e n).symm (marginalTick T e x.2))
  have hp := marginal_position T e p.1 x.2 ht ht'
  change cyclicRaw (twisted T e ((n+1)+d) j) (((deepMargTick T e d x).val:Nat)+t) = _
  rw [hv,Int.natCast_add,Int.add_assoc]
  exact (cyclic_contiguous p.2 hp.1 hp.2).trans (marginal_window T e p.1 x.2 ht ht')

theorem deep_marginal_law (d : Nat) (j : Row T ((n+1)+d)) (F : State T e n → ℝ) :
    mean (fun x => F (deepMargState T e d j x)) = mean F := by
  let : Nonempty (CopyTrail T e (n+1) d) := copyTrail_nonempty T e (n+1) d
  change av (fun x => F (deepMargState T e d j x)) = av F
  rw [av_pair]
  exact (av_congr fun tr => marginal_law T e (throughTrail T e (n+1) d j tr).1 F).trans (av_const _)

theorem deep_marginal_mass (d : Nat) :
    (Fintype.card (DeepMarginal T e n d):ℝ)/(angleAt T e ((n+1)+d)).q =
      trailMass T e (n+1) d * (1 - 4/(DualGauge.copies T e n:ℝ)) := by
  have hq : (0:ℝ) < (angleAt T e n).q := by exact_mod_cast (angleAt T e n).pos
  have hqd : (0:ℝ) < (angleAt T e ((n+1)+d)).q := by exact_mod_cast (angleAt T e ((n+1)+d)).pos
  have hL : (0:ℝ) < DualGauge.copies T e n := by
    have h := enough_turns T e (n:=n)
    exact_mod_cast (show 0 < DualGauge.copies T e n by omega)
  unfold trailMass
  rw [Fintype.card_prod]
  simp only [Marginal,PhaseIx,Stripe,Site,Fintype.card_prod,Fintype.card_fin]
  conv_rhs => lhs; lhs; rhs; rw [next_width_eq_parent T e n]
  unfold parentWidth
  have hh : 4 ≤ DualGauge.copies T e n := (by decide : 4≤8).trans (enough_turns T e)
  simp only [Nat.cast_mul,Nat.cast_sub hh,Nat.cast_ofNat]
  field_simp [hqd.ne',hL.ne']

#print axioms deep_marginal_law
#print axioms deep_marginal_mass
end ToralAbC.Nested.Descent.Shift.Paired

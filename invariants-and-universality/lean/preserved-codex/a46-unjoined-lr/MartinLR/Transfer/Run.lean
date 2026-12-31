import MartinLR.Transfer.Chance

/-! A finite fair-output experiment. History data must identify past
flags and support fresh-coordinate overwrites at every active trial.
There is no lower bound on conditional probabilities in these data. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Kernel
variable {k l T r s i h : N M} {H : N M → Fn M} {g : Fn M}
  {I J K L : Γ → N M}

namespace Mesh
variable {b m w a : N M} {F : Γ → Fn M} {W X : Γ → N M}

namespace Trial
variable {d θ j a₀ a₁ a₂ : N M} {R O Y Z B : Real M}

open Rates
variable {W : N M → N M → Prop} {s : N M}

def score (W : N M → N M → Prop) (j y : N M) := tally (fun i => W i y) j
def Experiment (W : N M → N M → Prop) (s l : N M) :=
  ∀ j, j<countTrials s → ∃ H : Fn M, ∃ U, Inside H ∧ SeqDef M U ∧
    (∀ y, y<l → ∀ i, i<j → (W i y ↔ U i (H y))) ∧
    ∀ a, Exposed (fun y => H y=a) l (ranks s) (invDelta s) (W j)

theorem scoreD (u : SeqDef M W) : Block.Table (score W) :=
  fun i y => tallyD (P:=fun _ j => W j _) (u (Num.norm (V.last _)) y.up) i

theorem next_score (u : SeqDef M W) (j y : N M) :
    score W (S j) y = score W j y + (if W j y then 1 else 0) := by
  have e : LocalPred M (fun i => W i y) := fun i => u i (Num.const y)
  unfold score
  rw [←Charge.ind_sum,←Charge.ind_sum,sigmaS (Charge.indD e)]
  rfl

theorem monotone_score (u : SeqDef M W) (j y : N M) :
    score W j y≤score W (S j) y := by rw [next_score u]; exact leP _ _

theorem step_iff (u : SeqDef M W) (j y : N M) :
    Trials.step (score W) j y ↔ W j y := by
  rw [Trials.step,next_score u]
  by_cases p : W j y
  · rw [ite_eq_left p,←succ_add]
    exact iff_of_true (IU823FO.next _) p
  rw [ite_eq_right p,←plus_eq,p0]
  exact iff_of_false (ir _) p

theorem via_history (u : SeqDef M W) {U : N M → N M → Prop}
    (v : SeqDef M U) (t : ∀ i, i<j → (W i x ↔ U i z)) :
    score W j x=score U j z := by
  unfold score
  rw [←Charge.ind_sum,←Charge.ind_sum]
  apply sigma_eq (Charge.indD (fun i => u i (Num.const _)))
    (Charge.indD (fun i => v i (Num.const _)))
  intro i l
  simp only [Charge.ind,t i l]

theorem min_delta (q : 10≤s) : 2≤invDelta s := by
  unfold invDelta
  rw [←show pow (1:N M)=2 from Rates.two]
  apply RR.Internal.Radius.pow_mono
  exact one_le_of_pos (RR.Internal.Energy.positive_times (ltS.mpr (zle _))
    (tll (ltS.mpr (zle _)) q))

theorem valid_run (u : SeqDef M W) (q : 10≤s) (t : Experiment W s l) :
    let B := score W
    (∀ y, y<l → B 0 y = 0) ∧
    (∀ j, j<countTrials s → ∀ y, y<l → B j y ≤ B (S j) y) ∧
    (∀ j, j<countTrials s → ∀ y, y<l → B (S j) y ≤ countTrials s) ∧
    ∀ j, j<countTrials s → ∃ H f : Fn M, Inside H ∧ Inside f ∧
      (∀ y, y<l → B j y = f (H y)) ∧
      ∀ a, tally (fun y => H y=a) l ≤
        invChance s*tally (fun y => H y=a ∧ Trials.step B j y) l := by
  have c (i y) : score W i y≤i :=
    (tally_card (P:=fun j => W j y) (fun j => u j (Num.const _)) i).subset
      (segment_card i) (fun _ => And.right)
  refine ⟨fun y _ => anti (c _ _) (zle _),fun j _ y _ => monotone_score u j y,
    fun _ a _ _ => ll (c _ _) (Sle.mpr a),fun j b => ?_⟩
  obtain ⟨H,U,o,w,r,e⟩ := t j b
  refine ⟨H,score U j,o,Block.Table.row (scoreD w) _,fun y a => via_history u w (r y a),fun m => ?_⟩
  have a := chance_all (P:=fun y => H y=m)
    (fun i => ((FnV.fixed o).call i).eq (Num.const _))
    (fun i => u (Num.const _) i) (min_delta q) (pow_pos _) (e m)
  unfold invChance
  simp only [←Counting.mul_eq,Limit.mul_bridge,step_iff u]
  exact a

end Trial
end Mesh
end Kernel
end CDF
end MartinLR.Transfer

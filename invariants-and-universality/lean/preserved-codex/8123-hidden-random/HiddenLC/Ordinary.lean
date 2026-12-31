import HiddenLC.Success
open Set MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.MissingMass (join split_join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum
open Filter
noncomputable section
namespace HiddenLC
open CohenWords
open FirstJump.Prescribed (OneGeneric)
local notation "R" => ActualTotalRecursiveIn
local notation "D" => ActualDegrees
local notation "δ" => actualDegree
local infixl:65 " ⊔ₜ " => fun x y => join (x,y)
local infix:50 " ≤ₜ " => ActualTuringLe
set_option maxHeartbeats 2500000
set_option maxRecDepth 4400
variable {A B G Z V S W T X Y : Tape}

open FirstJump.Prescribed (Fits fits_self cover fits_mask tape_eq)
variable {P Q : Tape → ℕ → Prop} {f g : ℕ → ℕ} {U : Tape → ℕ → ℕ → Prop}

open Letter
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at rawCylinder_open)
open InvariantsUniversality.Chapter8.MissingMass (join_continuous)
variable {Tst : ℕ → ℕ → Prop} {i w n j : ℕ}

open Encodable
variable {a b c d e h : ℕ → ℕ} {k m r : ℕ}


/-- A stronger Borel exceptional set. We exclude parameters at which
no single committed table covers every short target in the given cylinder.
In particular this covers every target missed by the whole open union. -/
def Miss (A : Tape) (J : ℕ → ℕ → Prop) (e n u : ℕ) (P : Tape) :=
  Rich (A ⊔ₜ P) e u ∧ ∀ w j, J (Nat.pair n (Nat.pair w u)) j →
    ¬ Good e (A ⊔ₜ P) (key n (Nat.pair w u) j)

theorem good_top (A : Tape) (e j : ℕ) : IsOpen {P | Good e (A ⊔ₜ P) j} :=
  ((good_open (A:=A) e).topology j).preimage
    (join_continuous.comp (continuous_const.prodMk continuous_id))

theorem conull {J : ℕ → ℕ → Prop} {e : ℕ} (p : Selected [L] A (Good e) J) (n u : ℕ) :
    ∀ᵐ P ∂fairHaar, ¬ Miss A J e n u P := by
  refine measure_local (S:={P | Miss A J e n u P}) ?_ ?_
  · apply (rich_meas A e u).inter
    apply meas_all
    intro w
    apply meas_all
    intro j
    by_cases t : J (Nat.pair n (Nat.pair w u)) j
    · simp only [t,true_implies]
      exact (good_top A e _).measurableSet.compl
    simp [t]
  intro w h
  let d := Nat.pair w u
  have l : d.unpair.1 = w := by simp [d]
  have b : d.unpair.2 = u := by simp [d]
  have v : High L d.unpair.1 (Miss A J e n u) := by rw [l];exact h
  obtain ⟨j,z⟩ := p.2.2.2 n d (table_exists (n:=n) (d:=d) v (fun _ r => by rw [b];exact r.1))
  have a := p.2.1 n d j z
  simp only [Accepts,scan,sectionTest,pack,Nat.unpair_pair,l] at a
  obtain ⟨P,_,t,s⟩ := hit_high a h (good_top A e _)
  exact s.2 w j z t

theorem program_conull (A : Tape) (e : ℕ) :
    ∀ᵐ P ∂fairHaar, ∀ r G V : Tape, OneGeneric (jumpTape (A ⊔ₜ P)) G →
      OneGeneric (A ⊔ₜ P ⊔ₜ r) G → program (A ⊔ₜ P) e G = data V →
      MartinLofRelative (A ⊔ₜ V) r → V ≤ₜ A ⊔ₜ P := by
  obtain ⟨J,p⟩ := select_tables [L] (good_open (A:=A) e)
  have t : ∀ᵐ P ∂fairHaar, ∀ n u, ¬ Miss A J e n u P :=
    eventually_countable_forall.mpr fun n => eventually_countable_forall.mpr (conull p n)
  filter_upwards [t] with P h r G V g a y m
  let B := A ⊔ₜ P
  obtain ⟨n,f⟩ := avoids_level p (below_l A V)
    (row_open (given_left (below_r A V)) (given_right _) .id) (row_cheap V) m
  have o : Given (B ⊔ₜ r) (program B e) := by
    simpa only [Given,program,merge_data] using
      ((given_left (below_l B r)).merge (given_right _)).fixed e
  have q := level_open p ((below_l A P).trans (below_l B r))
    (row_open o (given_left (below_r B r)) .id)
  rcases decide_family a q n with ⟨d,j,z,c⟩|⟨w,v,l⟩
  · rw [y] at c
    exact (f d j z c).elim
  by_contra k
  obtain ⟨u,_,b,c⟩ := rich_of_new g y k v
  apply h n u
  refine ⟨c,fun w' j z s => ?_⟩
  let d := Nat.pair w' u
  let t := key n d j
  obtain ⟨x,i,q⟩ := bit_cover r (depth t)
  obtain ⟨Y,v',x',r',p'⟩ := s x i
  simp only [key,Nat.unpair_pair] at v'
  apply l Y (b v')
  exact ⟨d,j,z,x',r',fun i u => (congrArg Bool.toNat (q i u).symm).trans (p' i u)⟩

/-- The prior random tape is chosen once, before all three quantified reals. -/
theorem hiddenRandomIndividual (A : Tape) :
    ∀ᵐ P ∂fairHaar, ∀ r G V : Tape, OneGeneric (jumpTape (join (A,P))) G →
      OneGeneric (join (join (A,P),r)) G → ActualTuringLe V (join (join (A,P),G)) →
      MartinLofRelative (join (A,V)) r → ActualTuringLe V (join (A,P)) := by
  filter_upwards [eventually_countable_forall.mpr (program_conull A)] with P h r G V g a v m
  obtain ⟨e,t⟩ := program_of_le v
  exact h e r G V g a t m


end HiddenLC

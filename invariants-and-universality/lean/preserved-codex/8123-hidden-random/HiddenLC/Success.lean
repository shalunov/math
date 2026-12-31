import HiddenLC.Lottery
import HiddenLC.Table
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
set_option maxHeartbeats 280000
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


theorem rich_at_open (A : Tape) (e u N k : ℕ) :
    IsOpen {P | RichAt (A ⊔ₜ P) e u N k} := by
  rw [isOpen_iff_forall_mem_open]
  rintro P ⟨g,v,h,t⟩
  let O (i : Fin N) (j : Fin k) :=
    {x : Tape | program (A ⊔ₜ x) e (g i) j (tapeNat (v i) j)}
  refine ⟨⋂ i, ⋂ j, O i j, fun y b => ⟨g,v,h,fun i => ⟨(t i).1,
    fun j u => mem_iInter.mp (mem_iInter.mp b i) ⟨j,u⟩⟩⟩,?_,?_⟩
  · apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    have p : IsOpen {x | run e (data x) j (tapeNat (v i) j)} :=
      (((given_right A).fixed e).read (.const _) (.const _)).topology 0
    exact p.preimage (join_continuous.comp
      ((join_continuous.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const))
  exact mem_iInter.mpr fun i => mem_iInter.mpr fun j => (t i).2 j j.isLt

theorem rich_meas (A : Tape) (e u : ℕ) : MeasurableSet {P | Rich (A ⊔ₜ P) e u} := by
  simp only [Rich,eventually_atTop]
  apply meas_all
  intro N
  apply meas_exists
  intro j
  apply meas_all
  intro k
  by_cases a : j ≤ k
  · simp only [a,true_implies]
    exact (rich_at_open A e u N k).measurableSet
  simp [a]

def code {k m : ℕ} (H : Bin k → Bin m) := (painter H).choose

theorem succeeds {n d k e : ℕ} (H : Bin k → Bin (d+n+2)) (z : Tape) (x : Tape)
    (t : Prefix (program B e G) k x)
    (a : H (addr k x) = addr (d+n+2) z) :
    MatchRow (program B e G) (data z) (key n d (code H)) := by
  obtain ⟨r,_,v⟩ := bit_cover x k
  have p := (painter H).choose_spec n d
  unfold MatchRow code
  rw [p.1]
  refine ⟨r,fun i h => ?_,fun i h => ?_⟩
  · have q : tapeNat r.testBit i = tapeNat x i := congrArg Bool.toNat (v i h)
    rw [q]
    exact t i h
  have b := (p.2 r).trans ((congrArg H ((addr_eq _ _ _).mpr v)).trans a)
  simp only [depth,key,Nat.unpair_pair] at h
  exact congrArg Bool.toNat (((addr_eq _ _ _).mp b i h).symm)

theorem point_risk {e n d m : ℕ} (eq : m = d+n+2) (h : Rich B e d.unpair.2) :
    ∀ᶠ k in atTop, risk uniform (fun H : Bin k → Bin m =>
      ¬ Good e B (key n d (code H))) ≤ 1/4 := by
  have : Nonempty (Bin m) := ⟨addr _ B⟩
  obtain ⟨N,gap⟩ := many_trials (Bin m)
  filter_upwards [h N] with k a
  obtain ⟨g,v,hv,b⟩ := a
  let s := Finset.univ.image fun i => addr k (v i)
  have c : s.card = N := by unfold s;rw [Finset.card_image_of_injective _ hv,Finset.card_univ,Fintype.card_fin]
  have l := miss_some (J:=Bin m) s
  rw [c] at l
  refine (risk_mono uniform_pos ?_).trans (l.trans gap.le)
  intro H t
  by_contra! u
  apply t
  intro z _
  obtain ⟨i,y,h⟩ := u (addr _ z.testBit)
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp y
  refine ⟨g j,by simpa only [key,Nat.unpair_pair] using (b j).1,?_⟩
  subst m
  exact succeeds (d:=d) (n:=n) H _ (v j) (b j).2 h

theorem table_exists {q : Tape → Prop} {e n d : ℕ} (hi : High L d.unpair.1 q)
    (b : ∀ P, q P → Rich (A ⊔ₜ P) e d.unpair.2) :
    ∃ j, Accepts [L] A (Good e) d (key n d j) := by
  suffices t : ∀ m, m = d+n+2 → ∃ j, Accepts [L] A (Good e) d (key n d j) from t _ rfl
  intro m eq
  have : Nonempty (Bin m) := ⟨addr _ A⟩
  let Q (xs : List Tape) := q (xs.headD A)
  have h : LocalHigh [L] d Q := hi
  obtain ⟨k,H,s⟩ := wins (J:=fun k => Bin k → Bin m) [L] d h
    (good_open (A:=A) e) (fun _ => uniform) (fun _ => uniform_pos) (fun _ => uniform_total _ _)
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num [factor]) (fun _ H => key n d (code H))
    (by rintro (_|⟨P,xs⟩) t g
        · exact False.elim t
        obtain ⟨_,rfl⟩ := (show Fits P d.unpair.1 ∧ xs = [] from t)
        exact point_risk (d:=d) (n:=n) eq (b P g))
  exact ⟨_,s⟩

end HiddenLC

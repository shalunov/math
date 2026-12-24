import PrintedLocalSelectionCategoryGeometry821
import PrintedRawClopenLotteryPrices844

open Set Function Filter MeasureTheory Topology TopologicalSpace
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.LocalSelection
noncomputable section

abbrev SelectionMeasureI := (n : ℕ)→(Fin n→ClopenCode)→Bool×Bool
abbrev SelectionMeasureII := (n : ℕ)→(Fin (n+1)→Bool×Bool)→ClopenCode

def measureSelectionBits (s : SelectionMeasureI) (bans : ℕ→ClopenCode) (n : ℕ) : Bool×Bool :=
  s n (fun i=>bans i)

def measureSelectionBan (s : SelectionMeasureII) (ps : ℕ→Bool×Bool) (n : ℕ) : ClopenCode :=
  s n (fun i=>ps i)

def measureLegalBans (ε : ℕ→ℝ≥0∞) (bans : ℕ→ClopenCode) : Prop :=
  ∀ n,fairHaar (bans n).carrier≤ε n

def MeasureSelectionWinningI (R : Tape→Tape→Prop) (A : Set Tape) (ε : ℕ→ℝ≥0∞)
    (s : SelectionMeasureI) : Prop :=
  ∀ bans,measureLegalBans ε bans →
    let r : Tape := fun n=>(measureSelectionBits s bans n).1
    let t : Tape := fun n=>(measureSelectionBits s bans n).2
    r∈A ∧ R r t ∧ ∀ n,r∉(bans n).carrier

def MeasureSelectionWinningII (R : Tape→Tape→Prop) (A : Set Tape) (ε : ℕ→ℝ≥0∞)
    (s : SelectionMeasureII) : Prop :=
  ∀ p : ℕ→Bool×Bool,measureLegalBans ε (measureSelectionBan s p) ∧
    let r : Tape := fun n=>(p n).1
    let t : Tape := fun n=>(p n).2
    ¬(r∈A ∧ R r t ∧ ∀ n,r∉(measureSelectionBan s p n).carrier)

def MeasureSelectionGameDetermined (R : Tape→Tape→Prop) (A : Set Tape) (ε : ℕ→ℝ≥0∞) : Prop :=
  (∃ s,MeasureSelectionWinningI R A ε s) ∨ (∃ s,MeasureSelectionWinningII R A ε s)

/-- Determinacy of the actual paired-bit and clopen-ban games, at the
positive histories and summable worst-case budget used in the proof. -/
def MeasureSelectionGames (R : Tape→Tape→Prop) : Prop :=
  ∀ (A : Set Tape) (ε : ℕ→ℝ≥0∞),
    (∀ n,0<ε n)→(∑' n,(4:ℝ≥0∞)^(n+1)*ε n)<fairHaar A →
    MeasureSelectionGameDetermined R A ε

theorem choose_measure_selection_budget {A : Set Tape} (ha : fairHaar A≠0) :
    ∃ ε : ℕ→ℝ≥0∞,(∀ n,0<ε n) ∧ (∑' n,(4:ℝ≥0∞)^(n+1)*ε n)<fairHaar A := by
  obtain ⟨c,hc,hcA⟩ := exists_between (bot_lt_iff_ne_bot.mpr ha)
  let ε : ℕ→ℝ≥0∞ := fun n=>c*budget n*((4:ℝ≥0∞)^(n+1))⁻¹
  have four (n : ℕ) : (4:ℝ≥0∞)^(n+1)≠0 := pow_ne_zero _ (by norm_num)
  have fourFin (n : ℕ) : (4:ℝ≥0∞)^(n+1)≠∞ := ENNReal.pow_ne_top (by norm_num)
  have hsum : (∑' n,budget n)=1 := by
    rw [show (fun k=>budget k)=(fun k : ℕ=>(2⁻¹ : ℝ≥0∞)^k*2⁻¹) from by
      funext k; exact pow_succ _ _]
    rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two]
    exact ENNReal.mul_inv_cancel (by simp) (by simp)
  have e (n : ℕ) : (4:ℝ≥0∞)^(n+1)*ε n=c*budget n := by
    unfold ε
    calc
      _ = c*budget n*((4:ℝ≥0∞)^(n+1)*((4:ℝ≥0∞)^(n+1))⁻¹) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel (four n) (fourFin n),mul_one]
  refine ⟨ε,fun n=>?_ ,?_⟩
  · unfold ε
    exact pos_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero hc.ne'
      (pow_ne_zero _ (by simp))) (ENNReal.inv_ne_zero.mpr (fourFin n)))
  · simp only [e,ENNReal.tsum_mul_left,hsum,mul_one]
    exact hcA

theorem no_measure_selection_II {R : Tape→Tape→Prop} (total : ∀ r,∃ t,R r t)
    (A : Set Tape) (ε : ℕ→ℝ≥0∞)
    (budget : (∑' n,(4:ℝ≥0∞)^(n+1)*ε n)<fairHaar A)
    (s : SelectionMeasureII) : ¬MeasureSelectionWinningII R A ε s := by
  intro win
  let U (n : ℕ) := ⋃ w : Fin (n+1)→Bool×Bool,(s n w).carrier
  have law (n : ℕ) (w : Fin (n+1)→Bool×Bool) : fairHaar (s n w).carrier≤ε n := by
    let p : ℕ→Bool×Bool := fun k=>if h : k<n+1 then w ⟨k,h⟩ else (false,false)
    have e : (fun i : Fin (n+1)=>p i)=w := by
      funext i
      change (if h : i.val<n+1 then w ⟨i.val,h⟩ else (false,false))=w i
      rw [dite_eq_left i.isLt]
    have h := (win p).1 n
    rwa [measureSelectionBan,e] at h
  have hU (n : ℕ) : fairHaar (U n)≤(4:ℝ≥0∞)^(n+1)*ε n := by
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (law n)).trans_eq ?_)
    simp [tsum_fintype,Finset.sum_const,Fintype.card_prod]
  have hbig : fairHaar (⋃ n,U n)<fairHaar A :=
    ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hU)).trans_lt budget
  have someOutside : (A\(⋃ n,U n)).Nonempty := by
    by_contra h
    have sub : A⊆⋃ n,U n := by
      intro r hr
      by_contra n
      exact h ⟨r,hr,n⟩
    exact (not_le_of_gt hbig) (measure_mono sub)
  obtain ⟨r,hr,hn⟩ := someOutside
  obtain ⟨t,ht⟩ := total r
  let p : ℕ→Bool×Bool := fun n=>(r n,t n)
  refine (win p).2 ⟨hr,ht,fun n hb=>hn ?_⟩
  exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨fun i=>p i,hb⟩⟩

#print axioms choose_measure_selection_budget
#print axioms no_measure_selection_II
end
end InvariantsUniversality.Chapter8.LocalSelection

import FirstJump.Shifted.Condition

/-! Open successful fibers. A trial inspects the entire prefix of oracle bits
below the code of a finite evaluation record. This implements finite queries,
including padding queries. A tie in this prefix blocks the run. A live invalid
record returns an empty proposal. No comparison is made using a tie as evidence. -/
open Set MeasureTheory
open scoped Classical Topology ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.Chapter8.MissingMass (join join_continuous)
open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open RR RR.Enum RR.Transport
namespace FirstJump.Shifted
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 1400
open RR.Cube (Point)
open InvariantsUniversality.InvariantChoice.FiniteHead (actualPairEvent_ae_prod_iff)
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_open)
open InvariantsUniversality.Chapter8.RawBudgetGame (Word rawCylinder)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

abbrev Data := (Tape × Point) × Tape × Tape
abbrev Index := ℕ × Word × ℕ

def cylinder : Option Word → Set Tape
  | none => ∅
  | some w => rawCylinder w

theorem cylinder_open : ∀ d, IsOpen (cylinder d)
  | none => isOpen_empty
  | some w => rawCylinder_open w

def oracle (z : Data) := join (Y z.1.1 z.1.2 z.2.2,z.2.1)

def Live (k : ℕ) (z : Data) := ∀ i < k, lhs z.2.2 i ≠ rhs z.1.2 i

theorem live_open (k : ℕ) : IsOpen {z | Live k z} := by
  have m (i) : IsOpen {z : Data | lhs z.2.2 i ≠ rhs z.1.2 i} :=
    (isClosed_eq ((continuous_lhs i).comp continuous_snd.snd)
      ((continuous_rhs i).comp continuous_fst.snd)).isOpen_compl
  have eq : {z | Live k z} = ⋂ i ∈ Set.Iio k, {z : Data | lhs z.2.2 i ≠ rhs z.1.2 i} := by
    ext z
    simp only [Set.mem_iInter,Set.mem_ofPred_eq,Live,Set.mem_Iio]
  rw [eq]
  exact Set.Finite.isOpen_biInter (Set.finite_Iio k) (fun i _ => m i)

private theorem locally_bit {A : Type} [TopologicalSpace A] {b : A → Tape} (h : Continuous b)
    (z : A) (i : ℕ) : ∀ᶠ x in 𝓝 z, b x i = b z i :=
  ((isOpen_discrete ({b z i} : Set Bool)).preimage ((continuous_apply i).comp h)).mem_nhds
    (Set.mem_singleton _)

theorem oracle_agree {z : Data} {k : ℕ} (h : Live k z) :
    ∀ᶠ z' in 𝓝 z, ∀ i < k, tapeNat (oracle z) i = tapeNat (oracle z') i := by
  refine (Filter.eventually_all_finite (Set.finite_Iio k)
    (p:=fun i z' => tapeNat (oracle z) i = tapeNat (oracle z') i)).mpr ?_
  intro i hi
  change i < k at hi
  have ht : i/2/2/2 < k := by omega
  have ha : ∀ᶠ z' : Data in 𝓝 z, answer z'.1.2 z'.2.2 (i/2/2/2) = answer z.1.2 z.2.2 (i/2/2/2) := by
    have l : Continuous (fun x : Data => lhs x.2.2 (i/2/2/2)) := (continuous_lhs _).comp continuous_snd.snd
    have r : Continuous (fun x : Data => rhs x.1.2 (i/2/2/2)) := (continuous_rhs _).comp continuous_fst.snd
    rcases lt_or_gt_of_ne (h _ ht) with w | w
    · filter_upwards [(isOpen_lt l r).mem_nhds (x:=z) w] with x hx
      exact (decide_eq_true hx).trans (decide_eq_true w).symm
    filter_upwards [(isOpen_lt r l).mem_nhds (x:=z) w] with x hx
    exact (decide_eq_false (not_lt.mpr (le_of_lt hx))).trans
      (decide_eq_false (not_lt.mpr (le_of_lt w))).symm
  filter_upwards [ha,locally_bit continuous_fst.fst z (i/2/2),
    locally_bit continuous_snd.snd z (i/2/2/2),locally_bit continuous_snd.fst z (i/2)]
    with x hx h1 h2 h3
  apply congrArg Bool.toNat
  simp only [oracle,Y,nameTape,join,hx,h1,h2,h3]

def Hit (j n i k : ℕ) (w : Word) (z : Data) :=
  Valid (oracle z) k ∧ row k (tag (exprAt j)) (Nat.pair n i) (Encodable.encode w)

def proposal (j n i k : ℕ) (w : Word) (z : Data) : Option (Option Word) :=
  if Live k z then some (if Hit j n i k w z then some w else none) else none

theorem proposal_open (j n i k : ℕ) (w : Word) (d : Option Word) :
    IsOpen {z | proposal j n i k w z = some d} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  change proposal j n i k w z = some d at hz
  have h : Live k z := by
    by_contra nh
    simp [proposal,nh] at hz
  filter_upwards [(live_open k).mem_nhds h,oracle_agree h] with x hx e
  have w' : Hit j n i k w x ↔ Hit j n i k w z := by
    exact and_congr_left' ⟨fun a => valid_transfer a (fun l hl => (e l hl).symm),
      fun a => valid_transfer a e⟩
  change proposal j n i k w x = some d
  change Live k x at hx
  simpa only [proposal,ite_eq_left hx,ite_eq_left h,w'] using hz

def run (a : Index) (q : ℕ) (z : Data) : Option (Option Word) :=
  match Encodable.decode (α:=ℕ × ℕ × Word) q with
  | none => some none
  | some (i,k,w) => proposal a.1 a.2.2 i k w z

theorem run_open (a : Index) (q : ℕ) (d : Option Word) :
    IsOpen {z | run a q z = some d} := by
  unfold run
  cases Encodable.decode (α:=ℕ × ℕ × Word) q with
  | none => by_cases h : none = d <;> simp [h]
  | some r => exact proposal_open _ _ _ _ _ _

theorem run_ready (a : Index) {z : Data} (h : Regular z.1.2 z.2.2) (q : ℕ) :
    ∃ d, run a q z = some d := by
  unfold run
  cases Encodable.decode (α:=ℕ × ℕ × Word) q with
  | none => exact ⟨none,rfl⟩
  | some r =>
    obtain ⟨i,k,w⟩ := r
    have l : Live k z := fun n _ => h n
    simp [proposal,l]

theorem run_raw (a : Index) {z : Data} (h : Regular z.1.2 z.2.2) (u : Tape) :
    (∃ q d, run a q z = some d ∧ u ∈ cylinder d) ↔ u ∈ rowOpen a.1 (oracle z) a.2.2 := by
  constructor
  · rintro ⟨q,d,e,hd⟩
    unfold run at e
    cases e' : Encodable.decode (α:=ℕ × ℕ × Word) q with
    | none =>
      rw [e'] at e
      cases e
      exact (notMem_empty _ hd).elim
    | some r =>
      obtain ⟨i,k,w⟩ := r
      rw [e'] at e
      have l : Live k z := fun n _ => h n
      change proposal _ _ _ _ _ z = some d at e
      rw [proposal,ite_eq_left l] at e
      split at e
      · next hit =>
        cases e
        exact ⟨i,w,(records_exact _ _ _ _).mp ⟨k,hit.1,hit.2⟩,hd⟩
      cases e
      exact (notMem_empty _ hd).elim
  rintro ⟨i,w,e,hd⟩
  obtain ⟨k,v,r⟩ := (records_exact _ _ _ _).mpr e
  have l : Live k z := fun n _ => h n
  have hit : Hit a.1 a.2.2 i k w z := ⟨v,r⟩
  refine ⟨Encodable.encode (i,k,w),some w,?_,hd⟩
  simp only [run,Encodable.encodek,proposal,ite_eq_left l,ite_eq_left hit]

end
end FirstJump.Shifted

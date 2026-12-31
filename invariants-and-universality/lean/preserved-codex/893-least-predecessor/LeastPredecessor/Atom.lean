import LeastPredecessor.Bounded
open Set MeasureTheory Encodable
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder rawCylinder_closed)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode rawCylinder_at)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum
namespace LeastPredecessor.Upper
noncomputable section
local notation "R" => ActualTotalRecursiveIn
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {O : Set (ℕ →. ℕ)} {A B G V S x y z : Tape} {c d e : Expr}
  {a b f g l m n i v w t h : ℕ → ℕ}
open Filter Topology

def cell (b k : ℕ) := {z : Tape | Agree k z b.testBit}

theorem cell_eq (b k : ℕ) : cell b k = rawCylinder (tapePrefix b.testBit k) :=
  Set.ext fun _ => (agree_cyl _ _ _).symm

theorem cell_mass (b k : ℕ) : fairHaar.real (cell b k) = ((2:ℝ)^k)⁻¹ := by
  rw [cell_eq, word_mass, prefix_length]

theorem cell_meas (b k : ℕ) : MeasurableSet (cell b k) :=
  cell_eq b k ▸ (rawCylinder_closed _).measurableSet

def event (c : Expr) (B : Tape) (k : ℕ) (G : Tape) (h : ℕ) :=
  {z : Tape | writes c (join (B,z)) h k G}

def hit (c : Expr) (B : Tape) (k : ℕ) (G : Tape) := ⋃ h, event c B k G h

def atom (c : Expr) (B G : Tape) := {z : Tape | computes c (join (B,z)) G}

variable {k h t b : ℕ}

theorem event_reads (c : Expr) (B : Tape) (k : ℕ) (G : Tape) (h : ℕ) :
    Reads h (fun z => writes c (join (B,z)) h k G) :=
  fun _ _ he hu => hu.localize ((Agree.refl _ B).weave he)

theorem event_meas (c : Expr) (B : Tape) (k : ℕ) (G : Tape) (h : ℕ) :
    MeasurableSet (event c B k G h) :=
  tile_meas (event_reads _ _ _ _ _)

theorem event_mono (c : Expr) (B : Tape) (k : ℕ) (G : Tape) :
    Monotone (event c B k G) :=
  fun _ _ le _ hu => writes.grow hu le

theorem mem_hit : z ∈ hit c B k G ↔
    ∀ i < k, Evaluates (tapeNat (join (B,z))) c i (tapeNat G i) := by
  rw [hit,mem_iUnion]
  exact writes_iff _ _ _ _

theorem hit_anti (c : Expr) (B G : Tape) : Antitone fun k => hit c B k G :=
  fun _ _ h _ u => mem_hit.mpr fun i hi => mem_hit.mp u i (hi.trans_le h)

theorem hit_meas (c : Expr) (B : Tape) (k : ℕ) (G : Tape) : MeasurableSet (hit c B k G) :=
  MeasurableSet.iUnion (event_meas _ _ _ _)

theorem hit_inter (c : Expr) (B G : Tape) : (⋂ k, hit c B k G) = atom c B G := by
  ext z
  rw [mem_iInter]
  exact ⟨fun u i => mem_hit.mp (u (i+1)) i (by omega),fun u _ => mem_hit.mpr fun i _ => u i⟩

theorem atom_meas (c : Expr) (B G : Tape) : MeasurableSet (atom c B G) := by
  rw [← hit_inter]
  exact MeasurableSet.iInter fun _ => hit_meas _ _ _ _

theorem hit_limit (c : Expr) (B G : Tape) :
    Tendsto (fun k => fairHaar (hit c B k G)) atTop (𝓝 (fairHaar (atom c B G))) := by
  rw [← hit_inter]
  exact tendsto_measure_iInter_atTop (fun _ => (hit_meas _ _ _ _).nullMeasurableSet)
    (hit_anti c B G) ⟨0,measure_ne_top _ _⟩

theorem increase_real {U : ℕ → Set Tape} (h : Monotone U) :
    Tendsto (fun n => fairHaar.real (U n)) atTop (𝓝 (fairHaar.real (⋃ n, U n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop h)

theorem split_mass {E : Set Tape} (hE : MeasurableSet E) {P : Tape → Prop}
    (hP : Reads h P) (hn : ∀ b, 2 * fairHaar.real (cell b h ∩ E) ≤ fairHaar.real (cell b h)) :
    2 * fairHaar.real ({z | P z} ∩ E) ≤ fairHaar.real {z | P z} := by
  have hd : (↑(tiles h P) : Set Word).PairwiseDisjoint rawCylinder := by
    intro u hu v hv hne
    apply disjoint_left.mpr
    intro y hy hz
    change tapePrefix y u.length = u at hy
    change tapePrefix y v.length = v at hz
    rw [tile_length hu] at hy
    rw [tile_length hv] at hz
    exact hne (hy.symm.trans hz)
  have he : (↑(tiles h P) : Set Word).PairwiseDisjoint (fun w => rawCylinder w ∩ E) :=
    fun a ha b hb hne => (hd ha hb hne).mono inter_subset_left inter_subset_left
  rw [← tiles_eq hP,ClopenCode.carrier,iUnion_inter]
  simp_rw [iUnion_inter]
  rw [measureReal_biUnion_finset he (fun w _ => (rawCylinder_closed w).measurableSet.inter hE),
    measureReal_biUnion_finset hd (fun w _ => (rawCylinder_closed w).measurableSet),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w hw
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hw
  simpa only [cell_eq] using hn b

/-- A positive atom admits a cylinder where the full computation has strict majority. -/
theorem majority_cell (hp : 0 < fairHaar (atom c B G)) :
    ∃ b t, fairHaar.real (cell b t) < 2 * fairHaar.real (cell b t ∩ atom c B G) := by
  have pos : 0 < fairHaar.real (atom c B G) :=
    ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  have lim : Tendsto (fun k => fairHaar.real (hit c B k G)) atTop
      (𝓝 (fairHaar.real (atom c B G))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (hit_limit _ _ _)
  obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds
    (show fairHaar.real (atom c B G) < 2 * fairHaar.real (atom c B G) by linarith))).exists
  have sub : (⋃ h, event c B k G h ∩ atom c B G) = atom c B G := by
    rw [← iUnion_inter]
    exact inter_eq_self_of_subset_right (show atom c B G ⊆ hit c B k G from
      fun _ hu => mem_hit.mpr fun i _ => hu i)
  by_contra! hn
  have lt := increase_real (U:=fun h => event c B k G h ∩ atom c B G)
    (fun _ _ le => inter_subset_inter (event_mono c B k G le) Subset.rfl)
  rw [sub] at lt
  apply not_le_of_gt hk
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.mul lt)
    (increase_real (event_mono c B k G)) (Eventually.of_forall fun h =>
      split_mass (atom_meas _ _ _) (event_reads c B k G h) fun b => hn b h)

def majority (c : Expr) (B : Tape) (b t k : ℕ) (y : Tape) (h : ℕ) :=
  fairHaar.real (cell b t) < 2 * fairHaar.real (cell b t ∩ event c B k y h)

theorem majority_r (c : Expr) (B : Tape) (b t : ℕ) {n m h : ℕ → ℕ}
    (hn : R (tapeOracle B) n) (hm : R (tapeOracle B) m) (hh : R (tapeOracle B) h) :
    Check (tapeOracle B) (fun j => majority c B b t (n j) (m j).testBit (h j)) := by
  let P (j : ℕ) (z : Tape) := Agree t z b.testBit ∧
    writes c (join (B,z)) (h j) (n j) (m j).testBit
  have hd (j) : Reads (h j + t) (P j) := by
    intro y z he hu
    have he' : Agree (h j + t) y z := he
    exact ⟨(he'.symm.cut (by omega)).trans hu.1,
      event_reads _ _ _ _ _ y z (he'.cut (by omega)) hu.2⟩
  have u : Check (tapeOracle B) (fun p => P p.unpair.1 p.unpair.2.testBit) :=
    (agree_r (.const t) (Digits.mask .right) (Digits.mask (.const b))).and
      (writes_r c (Digits.weave (Digits.fixed (ActualTuringLe.refl B)) (Digits.mask .right))
        (hh.comp .left) (hn.comp .left) (Digits.mask (hm.comp .left)))
  have hc := (tiles_r P (hh.sum (.const t)) u).2
  apply (Check.lt (twoPow (hh.sum (.const t)))
    (product (product (.const 2) hc) (twoPow (.const t)))).congr
  intro j
  unfold majority
  rw [cell_mass, show cell b t ∩ event c B (n j) (m j).testBit (h j) = {z | P j z} from rfl,
      tile_value (hd j),← one_div,← mul_div_assoc,
      div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  norm_cast

theorem majority_find (hh : fairHaar.real (cell b t) <
    2 * fairHaar.real (cell b t ∩ atom c B G)) (k : ℕ) :
    ∃ m : ℕ, ∃ h, majority c B b t k m.testBit h := by
  have sub : cell b t ∩ atom c B G ⊆ ⋃ h, cell b t ∩ event c B k G h := by
    rintro z ⟨hz,hu⟩
    obtain ⟨h,hw⟩ := computes.prefix hu k
    exact mem_iUnion.mpr ⟨h,hz,hw⟩
  have le := measureReal_mono (μ:=fairHaar) sub
  have lim := increase_real (U:=fun h => cell b t ∩ event c B k G h)
    (fun _ _ l => inter_subset_inter Subset.rfl (event_mono _ _ _ _ l))
  have lim' := (tendsto_const_nhds (x:=(2:ℝ))).mul lim
  obtain ⟨h,hgt⟩ := (lim'.eventually (lt_mem_nhds (hh.trans_le
    (mul_le_mul_of_nonneg_left le (by norm_num))))).exists
  obtain ⟨m,_,hm⟩ := bit_cover G k
  refine ⟨m,h,lt_of_lt_of_le hgt (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by norm_num))⟩
  exact fun _ hz => ⟨hz.1,writes.target hz.2 (Agree.symm hm)⟩

theorem majority_unique (hh : fairHaar.real (cell b t) <
    2 * fairHaar.real (cell b t ∩ atom c B G)) (hm : majority c B b t k y h) :
    Agree k y G := by
  let D := cell b t ∩ event c B k y h
  let E := cell b t ∩ atom c B G
  by_contra hn
  have hd : Disjoint D E := disjoint_left.mpr fun _ u v => hn (writes.unique u.2 v.2)
  have hE : MeasurableSet E := (cell_meas _ _).inter (atom_meas _ _ _)
  have le := measureReal_mono (μ:=fairHaar)
    (show D ∪ E ⊆ cell b t from union_subset inter_subset_left inter_subset_left)
  rw [measureReal_union hd hE] at le
  change fairHaar.real (cell b t) < 2 * fairHaar.real D at hm
  change fairHaar.real (cell b t) < 2 * fairHaar.real E at hh
  linarith

/-- Arbitrary partial reverse program. Only the atom event requires all bits. -/
theorem atom_reduces (hp : 0 < fairHaar (atom c B G)) : ActualTuringLe G B := by
  obtain ⟨b,t,hh⟩ := majority_cell hp
  let P (i m : ℕ) := ∃ h, majority c B b t (i+1) m.testBit h
  have hP : Semi (tapeOracle B) (fun p => P p.unpair.1 p.unpair.2) := by
    unfold P
    apply semi_ex
    exact semi_check (majority_r _ _ _ _ ((projL .left).sum (.const 1)) (projR .left) .right)
  obtain ⟨f,hf,he⟩ := Semi.choose (P:=P) hP (fun i => majority_find hh _)
  have hf' := digit_r hf (.id)
  have eq : (fun i => tapeNat (f i).testBit i) = tapeNat G := by
    funext i
    obtain ⟨h,hw⟩ := he i
    exact congrArg Bool.toNat (majority_unique hh hw i (by omega))
  rw [eq] at hf'
  exact hf'

theorem mass_vanishes (c : Expr) (hn : ¬ ActualTuringLe G B) :
    Tendsto (fun k => fairHaar (hit c B k G)) atTop (𝓝 0) := by
  have h0 : fairHaar (atom c B G) = 0 :=
    nonpos_iff_eq_zero.mp (le_of_not_gt fun hp => hn (atom_reduces hp))
  simpa only [h0] using hit_limit c B G

end
end LeastPredecessor.Upper

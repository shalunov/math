import FirstJump.Transfer.Tape

namespace FirstJump.Transfer
open Set MeasureTheory Filter Encodable
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length
  rawCylinder rawCylinder_closed)
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at ClopenCode)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum
open RR.Binary (num)
open scoped ENNReal Topology Classical
noncomputable section
local notation "R" => ActualTotalRecursiveIn
variable {y z : Tape} {U : ℕ → Set Tape} {e i j k : ℕ}
  {l n m : ℕ → ℕ} {q t : ℝ} {L H : ℕ → ℝ}

private def probe (y : Tape) (e i : ℕ) (q t : ℝ) (k : ℕ) (z : Tape) :=
  seen y e i k z ∧ ∃ j < k, q < lo num z j ∧ hi num z j < t

private theorem probe_reads : Reads k (probe y e i q t k) := by
  rintro a b h ⟨h1,j,hj,l,u⟩
  refine ⟨seen_reads le_rfl a b h h1,j,hj,?_⟩
  have eq := RR.Binary.num_eq (j:=j) (fun r hr => h r (hr.trans hj))
  unfold lo hi at *
  rw [← eq]
  exact ⟨l,u⟩

private def hitCells (y : Tape) (e i : ℕ) (q t : ℝ) (k : ℕ) :=
  tiles k (probe y e i q t k)

private theorem probe_mono :
    Monotone (fun k => (hitCells y e i q t k).carrier) := by
  intro a b ha z hz
  obtain ⟨s,j,hj,h⟩ := (tiles_mem probe_reads z).mp hz
  exact (tiles_mem probe_reads z).mpr ⟨seen_mono ha s,j,hj.trans_le ha,h⟩

private theorem probe_exact (y : Tape) (d : Expr) (i : ℕ) (q t : ℝ) :
    (⋃ k, (hitCells y (tag d) i q t k).carrier) =
      oracleEnumeratedLevel (denote (tapeNat y) d) i ∩ scalar ⁻¹' Ioo q t := by
  rw [← stages_exact]
  ext z
  simp only [mem_iUnion,mem_inter_iff,stage_mem,mem_preimage,binary.inside_exact]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨h,j,_,a⟩ := (tiles_mem probe_reads z).mp hk
    exact ⟨⟨k,h⟩,j,a⟩
  · rintro ⟨⟨k,hk⟩,j,h⟩
    exact ⟨k+j+1,(tiles_mem probe_reads z).mpr ⟨seen_mono (by omega) hk,j,by omega,h⟩⟩

private theorem probe_count (e : ℕ) (hl : R (tapeOracle y) l)
    (hk : R (tapeOracle y) n) (hq : RC (tapeOracle y) L) (ht : RC (tapeOracle y) H) :
    R (tapeOracle y) (fun p => (hitCells y e (l p) (L p) (H p) (n p)).card) := by
  refine (tiles_r (fun p => probe y e (l p) (L p) (H p) (n p)) hk ?_).2
  apply Check.and (seen_r (.const e) (hl.comp .left) (hk.comp .left) .right)
  apply Check.ex (hk.comp .left)
  exact ((hq.reindex (projL .left)).compare (read_lo (projR .left) .right)).and
    ((read_hi (projR .left) .right).compare (ht.reindex (projL .left)))

/-- The strict half-density comparison has a finite witness. No upper
approximation to the measure and no computation of the limiting scalar is used. -/
theorem strict_semi (hU : Levels y U) (hl : R (tapeOracle y) l)
    (hq : RC (tapeOracle y) L) (ht : RC (tapeOracle y) H) :
    Semi (tapeOracle y) (fun p => L p < H p ∧
      ENNReal.ofReal (H p - L p) < 2 * fairHaar (U (l p) ∩ scalar ⁻¹' Ioo (L p) (H p))) := by
  obtain ⟨f,hf,eu⟩ := hU
  obtain ⟨d,rfl⟩ := recursiveIn_denoted (tapeNat y) hf
  let C (p k : ℕ) := hitCells y (tag d) (l p) (L p) (H p) k
  have hc := probe_count (tag d) (hl.comp .left) .right (hq.reindex .left) (ht.reindex .left)
  have hmass : RC (tapeOracle y) (fun u : ℕ =>
      fairHaar.real (C u.unpair.1 u.unpair.2).carrier) :=
    ((RC.nat hc).div (RC.pow2 .right)).congr (fun _ => (tile_mass _ _).symm)
  have fsem : Semi (tapeOracle y) (fun p =>
      ∃ k, H p < L p + (fairHaar.real (C p k).carrier + fairHaar.real (C p k).carrier)) :=
    semi_ex (semi_check ((ht.reindex .left).compare ((hq.reindex .left).add
      (hmass.add hmass))))
  apply ((semi_check (hq.compare ht)).and fsem).congr
  intro p
  apply and_congr_right
  intro hp
  have hm : Monotone (fun k => (C p k).carrier) := probe_mono
  have ue : U (l p) ∩ scalar ⁻¹' Ioo (L p) (H p) = ⋃ k, (C p k).carrier := by
    rw [← eu]
    exact (probe_exact _ _ _ _ _).symm
  rw [ue,hm.measure_iUnion,ENNReal.mul_iSup,lt_iSup_iff]
  apply exists_congr
  intro k
  rw [ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr hp.le) (by finiteness),
    ENNReal.toReal_mul,ENNReal.toReal_ofNat,two_mul,measureReal_def]
  exact (sub_lt_iff_lt_add'.symm)

/-- A stage covers a whole prefix if all its extensions to the stage length
have positive witnesses. This is the finite subcover search including ties
at finer dyadic endpoints. -/
private def whole (y : Tape) (e l m n k : ℕ) : Prop :=
  n ≤ k ∧ ∀ r < 2^k, num r.testBit n = num m.testBit n → seen y e l k r.testBit

private theorem whole_iff (y : Tape) (e l m n k : ℕ) :
    whole y e l m n k ↔ n ≤ k ∧ PiNat.cylinder m.testBit n ⊆ (stage y e l k).carrier := by
  constructor
  · rintro ⟨h,t⟩
    refine ⟨h,fun z hz => ?_⟩
    obtain ⟨r,b,u⟩ := bit_cover z k
    have e' := RR.Binary.num_eq (j:=n) (fun j hj => u j (hj.trans_le h))
    exact stage_mem.mpr (seen_reads le_rfl _ _ u (t r b (e'.trans (binary.eq_iff.mpr hz))))
  · rintro ⟨h,t⟩
    exact ⟨h,fun r _ u => stage_mem.mp (t (binary.eq_iff.mp u))⟩

private theorem whole_check (e : ℕ) (hl : R (tapeOracle y) l)
    (hm : R (tapeOracle y) m) (hn : R (tapeOracle y) n)
    {k : ℕ → ℕ} (hk : R (tapeOracle y) k) :
    Check (tapeOracle y) (fun p => whole y e (l p) (m p) (n p) (k p)) := by
  apply Check.and (Check.le hn hk)
  apply Check.all (twoPow hk)
  exact (Check.eq (read_num .right (hn.comp .left))
    (read_num (hm.comp .left) (hn.comp .left))).imp
    (seen_r (.const e) (hl.comp .left) (hk.comp .left) .right)

theorem dyadic_effective (hU : Levels y U) : Intervals y (fun i => dyadic num (U i)) := by
  obtain ⟨f,hf,eu⟩ := hU
  obtain ⟨d,rfl⟩ := recursiveIn_denoted (tapeNat y) hf
  let M := fun p : ℕ => p.unpair.2.unpair.1
  let N := fun p : ℕ => p.unpair.2.unpair.2.unpair.1
  let K := fun p : ℕ => p.unpair.2.unpair.2.unpair.2
  have m : R (tapeOracle y) M := projL .right
  have n : R (tapeOracle y) N := projL (projR .right)
  have k : R (tapeOracle y) K := projR (projR .right)
  refine ⟨_,_,_,_,semi_check (whole_check (tag d) .left m n k),read_lo m n,RC.zero,
    read_hi m n,fun i t => ?_⟩
  simp only [M,N,K,Nat.unpair_pair,whole_iff,sub_zero]
  have e : (⋃ j, (stage y (tag d) i j).carrier) = U i :=
    (stages_exact y d i).trans (eu i)
  constructor
  · rintro ⟨z,n,h,hz⟩
    obtain ⟨a,_,u⟩ := bit_cover z n
    have eq := RR.Binary.num_eq u
    have sub : PiNat.cylinder a.testBit n ⊆ U i := by
      intro w hw
      exact h (binary.eq_iff.mp ((binary.eq_iff.mpr hw).trans eq))
    have co : IsCompact (PiNat.cylinder a.testBit n) := by
      rw [← rawCylinder_at]
      exact (rawCylinder_closed _).isCompact
    obtain ⟨j,hj⟩ := co.elim_directed_cover _ (fun j =>
      (ClopenCode.carrier_clopen (stage y (tag d) i j)).2) (by rw [e]; exact sub)
      (stage_mono _ _ _).directed_le
    refine ⟨Nat.pair a (Nat.pair n (max n j)),?_⟩
    simp only [Nat.unpair_pair]
    refine ⟨⟨le_max_left _ _,hj.trans (stage_mono _ _ _ (le_max_right _ _))⟩,?_⟩
    simpa only [lo,hi,eq] using hz
  · rintro ⟨j,⟨_,h⟩,hz⟩
    refine ⟨_,_,?_,hz⟩
    rw [← e]
    exact h.trans (subset_iUnion (fun a => (stage y (tag d) i a).carrier) j.unpair.2.unpair.2)

end
end FirstJump.Transfer

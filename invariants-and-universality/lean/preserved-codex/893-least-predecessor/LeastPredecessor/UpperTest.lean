import LeastPredecessor.Atom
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
/-- The monograph's oracle enumeration convention. -/
def Enumerated (B : Tape) (U : ℕ → Set Tape) :=
  ∃ f : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle B) f ∧ ∀ n, oracleEnumeratedLevel f n = U n

theorem enumerate (P : ℕ → ℕ → Tape → Prop) (depth : ℕ → ℕ)
    (hd : R (tapeOracle B) depth)
    (hl : ∀ n i, Reads (depth i) (P n i))
    (he : Semi (tapeOracle B)
      (fun p => P p.unpair.1 p.unpair.2.unpair.1 p.unpair.2.unpair.2.testBit)) :
    Enumerated B (fun n => {z | ∃ i, P n i z}) := by
  obtain ⟨f,hf,e⟩ := RR.Prediction.guard he (prefix_r (projR .right) (hd.comp (projL .right)))
  refine ⟨f,hf,fun n => ?_⟩
  ext z
  simp only [oracleEnumeratedLevel,Set.mem_ofPred_eq,e,Nat.unpair_pair,Function.comp_apply,
    encode_injective.eq_iff]
  constructor
  · rintro ⟨i,w,⟨hp,rfl⟩,hz⟩
    exact ⟨_,hl _ _ _ _ (Agree.symm ((agree_cyl _ _ _).mp hz)) hp⟩
  rintro ⟨i,hi⟩
  obtain ⟨b,_,hb⟩ := bit_cover z (depth i)
  refine ⟨Nat.pair i b,tapePrefix b.testBit (depth i),?_⟩
  simp only [Nat.unpair_pair, and_true, agree_cyl]
  exact ⟨hl _ _ _ _ (Agree.symm hb) hi, Agree.symm hb⟩

/-- Strict comparison at the actual deadline. No later extensions are charged. -/
def cheap (c : Expr) (B : Tape) (l k : ℕ) (G : Tape) (h : ℕ) :=
  fairHaar (event c B k G h) < fairTestBudget l

theorem cheap_iff (c : Expr) (B : Tape) (l k : ℕ) (G : Tape) (h : ℕ) :
    cheap c B l k G h ↔
      (tiles h (fun z => writes c (join (B,z)) h k G)).card * 2^(l+1) < 2^h := by
  unfold cheap
  rw [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by unfold fairTestBudget; finiteness)]
  change fairHaar.real {z | writes c (join (B,z)) h k G} < _ ↔ _
  rw [tile_value (event_reads _ _ _ _ _), fairTestBudget, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, inv_pow,← one_div, div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  norm_cast

theorem cheap_r (c : Expr) {X Y : ℕ → Tape} (hx : Digits O X) (hl : R O l)
    (hn : R O n) (hy : Digits O Y) (hh : R O h) :
    Check O (fun j => cheap c (X j) (l j) (n j) (Y j) (h j)) := by
  have hc := (tiles_r (fun j z => writes c (join (X j,z)) (h j) (n j) (Y j)) hh
    (writes_r c ((hx.sub .left).weave (Digits.mask .right))
      (hh.comp .left) (hn.comp .left) (hy.sub .left))).2
  exact (Check.lt (product hc (twoPow (hl.sum (.const 1)))) (twoPow hh)).congr
    (fun j => (cheap_iff _ _ _ _ _ _).symm)

theorem event_congr {h k : ℕ} (c : Expr) (hB : Agree h A B) (hG : Agree k G y) :
    event c A k G h = event c B k y h := by
  ext z
  exact ⟨fun u => (writes.localize u (hB.weave (Agree.refl _ z))).target hG,
    fun u => (writes.localize u (hB.symm.weave (Agree.refl _ z))).target hG.symm⟩

theorem cheap_congr {h k l : ℕ} (c : Expr) (hB : Agree h A B) (hG : Agree k G y) :
    cheap c A l k G h ↔ cheap c B l k y h := by
  unfold cheap
  rw [event_congr c hB hG]

/-- Three initial fields in every search record. Remaining data are unrestricted here. -/
def width (q : ℕ) := q.unpair.1
def target (q : ℕ) := q.unpair.2.unpair.1
def deadline (q : ℕ) := q.unpair.2.unpair.2.unpair.1

def paid (c : Expr) (B : Tape) (l q : ℕ) (z : Tape) :=
  cheap c B l (width q) (target q).testBit (deadline q) ∧
  writes c (join (B,z)) (deadline q) (width q) (target q).testBit

theorem paid_r (c : Expr) {X Y : ℕ → Tape} (hx : Digits O X)
    (hl : R O l) (ha : R O a) (hy : Digits O Y) :
    Check O (fun j => paid c (X j) (l j) (a j) (Y j)) := by
  have hn := projL ha
  have hm := Digits.mask (projL (projR ha))
  have hh := projL (projR (projR ha))
  exact (cheap_r c hx hl hn hm hh).and (writes_r c (hx.weave hy) hh hn hm)

theorem paid_reads (c : Expr) (B : Tape) (l q : ℕ) :
    Reads (deadline q) (paid c B l q) :=
  fun _ _ he hu => ⟨hu.1,event_reads _ _ _ _ _ _ _ he hu.2⟩

theorem paid_mass (c : Expr) (B : Tape) (l q : ℕ) :
    fairHaar {z | paid c B l q z} ≤ fairTestBudget l := by
  by_cases hp : cheap c B l (width q) (target q).testBit (deadline q)
  · exact (measure_mono fun _ u => u.2).trans (le_of_lt hp)
  simp [paid,hp]

abbrev Schedule := ℕ → ℕ → ℕ → Prop
def UniqueAt (P : Schedule) := ∀ n j q r, P n j q → P n j r → q = r
def Listed (B : Tape) (P : Schedule) :=
  Semi (tapeOracle B) (fun p => P p.unpair.1 p.unpair.2.unpair.1 p.unpair.2.unpair.2)

def part (c : Expr) (B : Tape) (P : Schedule) (n j : ℕ) :=
  {z | ∃ q, P n j q ∧ paid c B (j+n) q z}

def level (c : Expr) (B : Tape) (P : Schedule) (n : ℕ) := ⋃ j, part c B P n j

variable {P : Schedule}

theorem part_mass (c : Expr) (B : Tape) (hp : UniqueAt P) (n j : ℕ) :
    fairHaar (part c B P n j) ≤ fairTestBudget (j+n) := by
  by_cases he : ∃ q, P n j q
  · obtain ⟨q,hq⟩ := he
    refine (measure_mono ?_).trans (paid_mass c B (j+n) q)
    rintro z ⟨r,hr,hu⟩
    rwa [hp n j q r hq hr]
  have h0 : part c B P n j = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨q,hq,_⟩ => he ⟨q,hq⟩
  simp [h0]

theorem level_mass (c : Expr) (B : Tape) (hp : UniqueAt P) (n : ℕ) :
    fairHaar (level c B P n) ≤ ((2:ℝ≥0∞)⁻¹)^n := by
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun j =>
    part_mass c B hp n j).trans (le_of_eq ?_))
  unfold fairTestBudget
  simp_rw [Nat.add_assoc,pow_add _ _ (n+1)]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two,pow_succ',← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]

theorem level_ce (c : Expr) (hp : Listed B P) : Enumerated B (level c B P) := by
  let Q (n i : ℕ) (z : Tape) := P n i.unpair.1 i.unpair.2 ∧
    paid c B (i.unpair.1 + n) i.unpair.2 z
  have hl (n i : ℕ) : Reads (deadline i.unpair.2) (Q n i) :=
    fun _ _ he hu => ⟨hu.1,paid_reads _ _ _ _ _ _ he hu.2⟩
  have he : Semi (tapeOracle B)
      (fun p => Q p.unpair.1 p.unpair.2.unpair.1 p.unpair.2.unpair.2.testBit) := by
    unfold Listed at hp
    unfold Q
    apply Semi.and
    · simpa only [Nat.unpair_pair] using hp.sub (.pair .left (projL .right))
    exact semi_check (paid_r c (Digits.fixed (ActualTuringLe.refl B))
      ((projL (projL .right)).sum .left) (projR (projL .right)) (Digits.mask (projR .right)))
  have eq : level c B P = fun n => {z | ∃ i, Q n i z} := by
    funext n
    ext z
    simp only [level,mem_iUnion,part,mem_ofPred_eq,Q]
    constructor
    · rintro ⟨j,q,u⟩
      exact ⟨Nat.pair j q,by simpa using u⟩
    · rintro ⟨i,hi⟩
      exact ⟨_,_,hi⟩
  rw [eq]
  exact enumerate Q _ (projL (projR (projR .right))) hl he

def tail (U : ℕ → Set Tape) (l : ℕ) := ⋃ j, U (j+(l+2))

theorem tail_ce {U : ℕ → Set Tape} (hu : Enumerated B U) : Enumerated B (tail U) := by
  obtain ⟨f,hf,e⟩ := hu
  let idx (p : ℕ) := Nat.pair (p.unpair.2.unpair.1 + (p.unpair.1+2)) p.unpair.2.unpair.2
  have hi : R (tapeOracle B) idx := .pair ((projL .right).sum (.sum .left (.const 2))) (projR .right)
  refine ⟨fun p => f (idx p),?_,fun n => ?_⟩
  · have eq : (fun i => f (idx i)) = (fun i => Part.some (idx i) >>= f) :=
      funext fun i => (Part.bind_some (idx i) f).symm
    rw [eq]
    exact Nat.RecursiveIn.comp hf hi
  ext z
  simp only [tail,mem_iUnion,← e,oracleEnumeratedLevel,Set.mem_ofPred_eq,idx,Nat.unpair_pair]
  constructor
  · rintro ⟨p,w,u⟩
    exact ⟨_,_,w,u⟩
  · rintro ⟨j,i,w,u⟩
    exact ⟨Nat.pair j i,w,by simpa using u⟩

theorem tail_mass {U : ℕ → Set Tape} (h : ∀ n, fairHaar (U n) ≤ ((2:ℝ≥0∞)⁻¹)^n) (l : ℕ) :
    fairHaar (tail U l) ≤ fairTestBudget l := by
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun j =>
    h (j+(l+2))).trans (le_of_eq ?_))
  simp_rw [pow_add _ _ (l+2)]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two,
    show l+2=l+1+1 by omega,pow_succ',← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
  rfl

theorem eventual_avoidance (c : Expr) (he : Listed B P) (hu : UniqueAt P)
    (hr : MartinLofRelative B S) : ∃ l, ∀ n ≥ l, S ∉ level c B P n := by
  obtain ⟨f,hf,e⟩ := tail_ce (level_ce c he)
  obtain ⟨l,h⟩ := hr f hf fun l => by rw [e]; exact tail_mass (level_mass c B hu) l
  rw [e,tail,mem_iUnion,not_exists] at h
  exact ⟨l+2,fun n hn => by simpa only [Nat.sub_add_cancel hn] using h (n-(l+2))⟩

end
end LeastPredecessor.Upper

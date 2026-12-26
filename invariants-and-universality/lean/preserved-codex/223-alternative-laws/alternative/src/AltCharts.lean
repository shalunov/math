import NerveInternal
import DegreeCharts
import GraphCoupling
import ProductCoupling

/-! Reciprocal oracle-program charts. The stage in each direction is the
finite closure of the nine actual instruction constructors at that depth.
A prefix distinguishes a total Boolean output within this finite stage. -/
open IU823
open IU1082 (real nat)
open ZFSet (pair)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
open scoped Classical ENNReal
noncomputable section
namespace IU223.Alt

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {M : U} {Z : TransitiveZF M} {α : Type*} {A : Box Z α}
variable {I J : Type} {L : ListIndex Z I} {K : ListIndex Z J}

open InvariantsUniversality.InvariantChoice.FiniteSlices (actualTapeDegreeSame
  actualTapeDegreeSame_equivalence)

def prefixId (x : Tape) : ℕ → ℕ
  | 0 => 0
  | k+1 => Nat.pair (prefixId x k) (bit x k)

theorem prefix_num {x : α → R M} {n : α → ℕ}
    (h : V A (fun a => real (x a).val)) (k : Num A n) :
    Num A (fun a => prefixId (x a).val (n a)) := by
  apply (Num.iter (s:=fun a i t => Nat.pair t (bit (x a).val i)) k (Num.const 0)
    ((Num.last _).pair (((h.up _).up _).bit
      (x:=fun a : (α × ℕ) × ℕ => (x a.1.1).val) ((Num.last A).up _)))).congr
  intro a
  induction n a with
  | zero => rfl
  | succ i ih => exact congrArg (fun t => Nat.pair t _) ih

theorem prefix_read {x y : Tape} {n : ℕ} (h : prefixId x n = prefixId y n) :
    ∀ i < n, x i = y i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [prefixId,prefixId,Nat.pair_eq_pair] at h
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact ih h.1 _ lt
    · have eq := h.2
      unfold bit at eq
      cases ex : x i <;> cases ey : y i <;> simp_all

theorem isolated (s : Set (R M)) (hs : s.Finite) (y : R M) :
    ∃ k, ∀ z ∈ s, prefixId z.val k = prefixId y.val k → z = y := by
  have d : ∀ z : R M, ∃ k, ∀ n ≥ k, prefixId z.val n = prefixId y.val n → z = y := by
    intro z
    by_cases h : z = y
    · exact ⟨0, fun _ _ _ => h⟩
    have ne : ∃ i, z.val i ≠ y.val i := by
      by_contra! e
      exact h (Subtype.ext (funext e))
    obtain ⟨i,hi⟩ := ne
    exact ⟨i+1,fun _ hn u => (hi (prefix_read u i hn)).elim⟩
  choose k hk using d
  exact ⟨hs.toFinset.sup k,fun z hz => hk z _ (Finset.le_sup (hs.mem_toFinset.mpr hz))⟩

def program (Z : TransitiveZF M) (n : ℕ) (x y : R M) :=
  seqCode (bit y.val) ∈ (stage Z x n.unpair.1).val ∧
    prefixId y.val n.unpair.2.unpair.1 = n.unpair.2.unpair.2

def readAt (Z : TransitiveZF M) (n : ℕ) (x y : R M) :=
  program Z n x y ∧ ∀ t, program Z n x t → t = y

def link (Z : TransitiveZF M) (n : ℕ) (x y : R M) :=
  readAt Z n.unpair.1 x y ∧ readAt Z n.unpair.2 y x

theorem link_func {x y z : R M} {n : ℕ} (h : link Z n x y) (t : link Z n x z) :
    y = z := t.1.2 _ h.1.1

theorem link_inverse {x y z : R M} {n : ℕ} (h : link Z n x y) (t : link Z n z y) :
    x = z := t.2.2 _ h.2.1

theorem read_iff (Z : TransitiveZF M) (x y : R M) :
    (∃ n, readAt Z n x y) ↔ ActualTuringLe y.val x.val := by
  rw [Turing_stage Z x]
  constructor
  · rintro ⟨n,h,_⟩
    exact ⟨n.unpair.1,h.1⟩
  · rintro ⟨i,hi⟩
    have s := (finite_stage Z x i).preimage (seq_injective (M:=M)).injOn
    obtain ⟨k,hk⟩ := isolated _ s y
    refine ⟨Nat.pair i (Nat.pair k (prefixId y.val k)),?_⟩
    simp only [readAt,program,Nat.unpair_pair]
    exact ⟨⟨hi,trivial⟩, fun z hz => hk z hz.1 hz.2⟩

theorem deg_iff (x y : R M) : deg M x.val = deg M y.val ↔ actualTapeDegreeSame x.val y.val := by
  have e : deg M x.val = deg M y.val ↔ actualDegree x.val = actualDegree y.val := by
    constructor
    · intro h
      apply (mem_deg x.property).mp
      rw [← h]
      exact (mem_deg x.property).mpr rfl
    · intro h
      apply ZFSet.ext
      intro t
      simp only [deg,ZFSet.mem_range]
      constructor
      · rintro ⟨⟨a,ha,k⟩,rfl⟩
        exact ⟨⟨a,ha,k.trans h⟩,rfl⟩
      · rintro ⟨⟨a,ha,k⟩,rfl⟩
        exact ⟨⟨a,ha,k.trans h.symm⟩,rfl⟩
  exact e.trans (actualDegree_eq_iff _ _)

theorem cover (Z : TransitiveZF M) (x y : R M) :
    (∃ n, link Z n x y) ↔ deg M x.val = deg M y.val := by
  rw [deg_iff]
  constructor
  · rintro ⟨n,h,g⟩
    exact ⟨(read_iff Z y x).mp ⟨_,g⟩,(read_iff Z x y).mp ⟨_,h⟩⟩
  · intro h
    obtain ⟨n,hn⟩ := (read_iff Z y x).mpr h.1
    obtain ⟨m,hm⟩ := (read_iff Z x y).mpr h.2
    exact ⟨Nat.pair m n,by simp [link,hm,hn]⟩

theorem real_eq {x y : R M} : real x.val = real y.val ↔ x = y :=
  ⟨fun h => Subtype.ext (IU1082.real_injective h),fun h => by rw [h]⟩

theorem dprogram {n : α → ℕ} {x y : α → R M} (hn : Num A n)
    (hx : V A (fun a => real (x a).val)) (hy : V A (fun a => real (y a).val)) :
    D A (fun a => program Z (n a) (x a) (y a)) := by
  have u := V.seq (A:=A) (x:=fun a => bit (y a).val)
    ((hy.up _).bit (x:=fun p : α × ℕ => (y p.1).val) (Num.last _))
  exact (u.mem (V.stage (p:=x) hx hn.left)).and
    ((prefix_num (x:=y) hy hn.right.left).eq hn.right.right)

theorem dreadAt {n : α → ℕ} {x y : α → R M} (hn : Num A n)
    (hx : V A (fun a => real (x a).val)) (hy : V A (fun a => real (y a).val)) :
    D A (fun a => readAt Z (n a) (x a) (y a)) := by
  have r := V.snd A (Re Z)
  have t := dprogram (x:=fun p : α × R M => x p.1) (y:=Prod.snd) (hn.up _) (hx.up _) r
  have e : D (A.prod (Re Z)) (fun p => p.2 = y p.1) :=
    (r.eq (hy.up _)).congr fun p => real_eq (x:=p.2) (y:=y p.1)
  exact (dprogram (x:=x) (y:=y) hn hx hy).and (D.each (Re Z) (t.imp e))

theorem dlink {n : α → ℕ} {x y : α → R M} (hn : Num A n)
    (hx : V A (fun a => real (x a).val)) (hy : V A (fun a => real (y a).val)) :
    D A (fun a => link Z (n a) (x a) (y a)) :=
  (dreadAt (x:=x) (y:=y) hn.left hx hy).and (dreadAt (x:=y) (y:=x) hn.right hy hx)

theorem program_charts (Z : TransitiveZF M) :
    D (((N Z).prod (Re Z)).prod (Re Z)) (fun a => link Z a.1.1 a.1.2 a.2) ∧
    (∀ n x y z, link Z n x y → link Z n x z → y = z) ∧
    (∀ n x y z, link Z n x y → link Z n z y → x = z) ∧
    ∀ x y, (∃ n, link Z n x y) ↔ deg M x.val = deg M y.val := by
  have n : Num ((N Z).prod (Re Z)) Prod.fst := V.fst _ _
  exact ⟨dlink (x:=fun p : (ℕ × R M) × R M => p.1.2) (y:=Prod.snd) (n.up _)
    ((V.snd (N Z) (Re Z)).up _) (V.snd _ _),fun _ _ _ _ => link_func,
    fun _ _ _ _ => link_inverse,cover Z⟩

/-- Compatibility, without identifying the model's powerset with the ambient one. -/
theorem external_trace (Z : TransitiveZF M) :
    ∃ c : ℕ → RNC.Chart Tape, ∀ x y : R M, (∃ n, link Z n x y) ↔
      ∃ n, x.val ∈ (c n).s ∧ (c n).f x.val = y.val := by
  obtain ⟨c,h,k⟩ := RNC.degree_charts
  refine ⟨c,fun x y => ?_⟩
  rw [cover Z,deg_iff]
  exact ⟨k _ _,by rintro ⟨n,m,e⟩; exact e ▸ h n _ m⟩

end IU223.Alt

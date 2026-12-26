import IUActualGroundForcing
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.Data.List.OfFn
import IUCantorHaarPrefixDifferentiationStock

/-!
# §10.8.2. Random reals and the exact target statement

All reals are coded as subsets of the von Neumann naturals. A positive Borel
code is itself a condition. The preorder is inclusion modulo null sets.
In particular the natural number n is the code of the positive cylinder
x(n) = 1. This convention permits literal use of the ground membership table.
-/
noncomputable section
namespace IU1082
open IUActualGroundForcing ZFSet MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical

def nat (n : ℕ) : ZFSet.{0} := (n : Ordinal.{0}).toZFSet

theorem nat_injective : Function.Injective nat := by
  intro i j h
  have := congrArg ZFSet.rank h
  simpa [nat] using this

def real (x : Cantor) : ZFSet.{0} :=
  ZFSet.range fun n : {n // x n = true} => nat n.val

theorem mem_real (x : Cantor) (n : ℕ) : nat n ∈ real x ↔ x n = true := by
  rw [real, mem_range]
  exact ⟨fun ⟨i,h⟩ => nat_injective h ▸ i.property, fun h => ⟨⟨n,h⟩,rfl⟩⟩

theorem real_injective : Function.Injective real := by
  intro x y h
  funext i
  have hh := (mem_real x i).symm.trans ((h ▸ Iff.rfl : nat i ∈ real x ↔ nat i ∈ real y).trans
    (mem_real y i))
  exact Bool.eq_iff_iff.mpr hh

def graph (a : ℕ → ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range fun n => pair (nat n) (a n)

theorem mem_graph (a : ℕ → ZFSet.{0}) (n : ℕ) (z : ZFSet.{0}) :
    pair (nat n) z ∈ graph a ↔ a n = z := by
  rw [graph, mem_range]
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨e,r⟩ := pair_injective h
    exact nat_injective e ▸ r
  · exact fun h => ⟨n,congrArg _ h⟩

theorem graph_injective : Function.Injective graph := by
  intro a b h
  funext i
  rw [← mem_graph,h,mem_graph]

inductive Code where
  | bit (n : ℕ)
  | neg (c : Code)
  | join (s : ℕ → Code)

namespace Code

def denote : Code → Set Cantor
  | .bit n => {x | x n = true}
  | .neg c => c.denoteᶜ
  | .join s => ⋃ n, (s n).denote

def raw : Code → ZFSet.{0}
  | .bit n => nat n
  | .neg c => pair (nat 0) c.raw
  | .join s => pair (nat 1) (graph fun n => (s n).raw)

private theorem nat_ne_pair (n : ℕ) (x y : ZFSet.{0}) : nat n ≠ pair x y := by
  intro h
  cases n with
  | zero =>
    have hm : ({x} : ZFSet) ∈ nat 0 := h.symm ▸ (mem_insert _ _ : ({x} : ZFSet) ∈ pair x y)
    simp [nat] at hm
  | succ k =>
    have hm : (∅ : ZFSet) ∈ nat (k+1) := by
      rw [← Ordinal.toZFSet_zero, nat, Ordinal.toZFSet_mem_toZFSet_iff]
      simp
    rw [h, ZFSet.pair, mem_insert_iff, mem_singleton] at hm
    rcases hm with e | e
    · exact notMem_empty x (e.symm ▸ mem_singleton.mpr rfl)
    · exact notMem_empty x (e.symm ▸ mem_insert x {y})

theorem raw_injective : Function.Injective raw := by
  intro a b
  induction a generalizing b with
  | bit n =>
    cases b with
    | bit m => exact fun h => congrArg bit (nat_injective h)
    | neg _ | join _ => exact fun h => (nat_ne_pair n _ _ h).elim
  | neg c ih =>
    cases b with
    | bit n => exact fun h => (nat_ne_pair n _ _ h.symm).elim
    | neg d => exact fun h => congrArg neg (ih (pair_injective h).2)
    | join _ => exact fun h => (Nat.zero_ne_one (nat_injective (pair_injective h).1)).elim
  | join s ih =>
    cases b with
    | bit n => exact fun h => (nat_ne_pair n _ _ h.symm).elim
    | neg _ => exact fun h => (Nat.zero_ne_one (nat_injective (pair_injective h).1.symm)).elim
    | join t =>
      intro h
      have e := graph_injective (pair_injective h).2
      exact congrArg join (funext fun i => ih i (congrFun e i))

theorem measurable (c : Code) : MeasurableSet c.denote := by
  induction c with
  | bit n => exact (measurable_pi_apply n : Measurable (fun x : Cantor => x n)) (measurableSet_singleton true)
  | neg c ih => exact ih.compl
  | join s ih => exact MeasurableSet.iUnion ih

def meet (c d : Code) : Code := .neg (.join fun i => if i = 0 then c.neg else d.neg)

theorem denote_meet (c d : Code) : (c.meet d).denote = c.denote ∩ d.denote := by
  ext x
  simp only [meet,denote,Set.mem_compl_iff,Set.mem_iUnion,Set.mem_inter_iff,not_exists]
  constructor
  · intro h
    constructor
    · simpa [denote] using h 0
    · simpa [denote] using h 1
  · rintro ⟨hc,hd⟩ i
    split <;> simp [denote,hc,hd]

def empty : Code := (bit 0).meet (bit 0).neg

theorem denote_empty : empty.denote = ∅ := by
  simp [empty, denote_meet, denote]

end Code

/-- Avoid every null set with an actual ground code. -/
def R (M : ZFSet.{0}) : Set Cantor :=
  {x | ∀ a : Code, a.raw ∈ M → fairHaar a.denote = 0 → x ∉ a.denote}

private abbrev NullCodes (M : ZFSet.{0}) :=
  {a : Code // a.raw ∈ M ∧ fairHaar a.denote = 0}

private theorem null_count (M : ZFSet.{0}) (h : Countable (↥M)) :
    Countable (NullCodes M) :=
  Function.Injective.countable
    (f := fun c : NullCodes M => (⟨c.val.raw,c.property.1⟩ : ↥M))
    fun _ _ e => Subtype.ext (Code.raw_injective (congrArg Subtype.val e))

private theorem random_eq (M : ZFSet.{0}) :
    R M = (⋃ a : NullCodes M, a.val.denote)ᶜ := by
  ext x
  simp only [R,Set.mem_ofPred_eq,Set.mem_compl_iff,Set.mem_iUnion,not_exists]
  exact ⟨fun hx c => hx _ c.property.1 c.property.2,fun hx c hc h0 => hx ⟨c,hc,h0⟩⟩

theorem R_measurable (M : ZFSet.{0}) (h : Countable (↥M)) : MeasurableSet (R M) := by
  let := null_count M h
  rw [random_eq]
  exact (MeasurableSet.iUnion fun a => a.val.measurable).compl

theorem R_ae (M : ZFSet.{0}) (h : Countable (↥M)) : ∀ᵐ x ∂fairHaar, x ∈ R M := by
  let := null_count M h
  rw [random_eq, ae_iff]
  change fairHaar (⋃ a : NullCodes M, a.val.denote)ᶜᶜ = 0
  rw [compl_compl]
  exact measure_iUnion_null fun a => a.property.2

namespace Dyadic

open InvariantsUniversality.Chapter4.Eggleston hiding Cantor
open Filter
open scoped Topology

/-- A finite binary string, extended by zeroes only to use the cylinder API. -/
def pad {n : ℕ} (s : Fin n → Bool) : Cantor :=
  fun i => if h : i < n then s ⟨i,h⟩ else false

def number {n : ℕ} (s : Fin n → Bool) : ℕ :=
  Nat.pair n (Encodable.encode (List.ofFn s))

/-- The code of any cylinder in which the condition occupies strictly more than half. -/
def majority (U : Set Cantor) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (s : Fin n → Bool), number s = k ∧
    fairHaar.real (cantorPrefixObservations.cell n (pad s)) / 2 <
      fairHaar.real (cantorPrefixObservations.cell n (pad s) ∩ U)

theorem exists_majority {U : Set Cantor} (hm : MeasurableSet U) (hp : fairHaar U ≠ 0) :
    ∃ k, majority U k := by
  obtain ⟨x,hx,hlim⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp
    (ae_restrict_of_ae (haar_dyadic_density_ae U hm))
  rw [Set.indicator_of_mem hx, Pi.one_apply] at hlim
  obtain ⟨n,hn⟩ := (hlim.eventually (lt_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num))).exists
  let s := cantorPrefix n x
  refine ⟨number s,n,s,rfl,?_⟩
  have he : cantorPrefixObservations.cell n (pad s) = cantorPrefixObservations.cell n x := by
    rw [cantorPrefixObservations_cell,cantorPrefixObservations_cell]
    ext y
    simp only [PiNat.mem_cylinder_iff]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    simp [pad,hi,s,cantorPrefix]
  rw [he]
  have hpos : 0 < fairHaar.real (cantorPrefixObservations.cell n x) :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm (haar_prefix_real_ne_zero n x))
  change 1 / 2 < fairHaar.real (cantorPrefixObservations.cell n x ∩ U) /
    fairHaar.real (cantorPrefixObservations.cell n x) at hn
  linarith [(lt_div_iff₀ hpos).mp hn]

theorem intersect {U V : Set Cantor} (hm : MeasurableSet V) {k : ℕ}
    (hu : majority U k) (hv : majority V k) : fairHaar (U ∩ V) ≠ 0 := by
  obtain ⟨n,s,rfl,hs⟩ := hu
  obtain ⟨m,t,he,ht⟩ := hv
  obtain ⟨rfl,he'⟩ := Nat.pair_eq_pair.mp he
  obtain rfl := List.ofFn_injective (Encodable.encode_injective he')
  let C := cantorPrefixObservations.cell m (pad t)
  have hC : MeasurableSet C := cantorPrefixObservations.cell_measurable _ _
  have le : fairHaar.real ((C ∩ U) ∪ (C ∩ V)) ≤ fairHaar.real C :=
    measureReal_mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  intro hzero
  have hnull : AEDisjoint fairHaar (C ∩ U) (C ∩ V) :=
    measure_mono_null (show (C ∩ U) ∩ (C ∩ V) ⊆ U ∩ V from fun _ h => ⟨h.1.2,h.2.2⟩) hzero
  rw [measureReal_union₀ (hC.inter hm).nullMeasurableSet hnull] at le
  exact (not_lt_of_ge le) (by
    change fairHaar.real C / 2 < fairHaar.real (C ∩ U) at hs
    change fairHaar.real C / 2 < fairHaar.real (C ∩ V) at ht
    linarith)

end Dyadic

variable {M N : ZFSet.{0}}

/-- Ground replacement sending a coded sequence to a name, discarding
coordinates whose code is absent from the positive carrier. -/
def bitsName (P : InternalForcing M) (s : ℕ → ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range fun i : {n // s n ∈ P.carrier} => pair (checkName P (nat i.val)) (s i.val)

/-- The predicate for an ordinary countable-choice instance. Both candidates
and refinements are ground conditions. There is no generic real here. -/
def eligible (P : InternalForcing M) (rep : P.Conditions → Code)
    (D : ZFSet.{0}) (n k : ℕ) (p : P.Conditions) : Prop :=
  pair (nat n) p.val ∈ D ∧ ∃ q, P.le q p ∧ Dyadic.majority (rep q).denote k

/-- A countable transitive set with the internal presentation of random forcing.
The last fields specify the extra finite fragment used in the random ingress.
Choice is for the displayed ground formula with absolute strict cylinder
comparisons. It need only return a ground matrix of syntactic codes. -/
structure RandomModel (M : ZFSet.{0}) where
  P : InternalForcing M
  count : Countable (↥M)
  base : GroundBase M
  rep : P.Conditions → Code
  ground : ∀ p, (rep p).raw ∈ M
  raw : ∀ p, (rep p).raw = p.val
  pos : ∀ p, fairHaar (rep p).denote ≠ 0
  all : ∀ c : Code, c.raw ∈ M → fairHaar c.denote ≠ 0 → ∃ p, rep p = c
  order : ∀ p q, P.le p q ↔ fairHaar ((rep p).denote \ (rep q).denote) = 0
  nat_mem : ∀ n, nat n ∈ M
  check_mem : ∀ {a}, a ∈ M → checkName P a ∈ M
  id_mem : graph nat ∈ M
  restrict_mem : ∀ {s}, graph s ∈ M → bitsName P s ∈ M
  meet_mem : ∀ {a b : Code}, a.raw ∈ M → b.raw ∈ M → (a.meet b).raw ∈ M
  tag_mem : ∀ {s}, graph s ∈ M → graph (fun n => pair (nat 1) (s n)) ∈ M
  choose : ∀ {D}, D ∈ M → ∃ s : ℕ → ℕ → Code,
    graph (fun i => graph (fun j => (s i j).raw)) ∈ M ∧
    ∀ n k, (∃ p, eligible P rep D n k p ∧ s n k = rep p) ∨
      (¬∃ p, eligible P rep D n k p) ∧ s n k = Code.empty

/-- Stage of the random extension over the specified ground. -/
abbrev RandomStage := RandomModel

variable (A : RandomModel M)

/-- The actual filter determined by point membership. -/
def RandomModel.G (x : Cantor) : Set A.P.Conditions := {p | x ∈ (A.rep p).denote}

def RandomModel.ext (x : Cantor) : ZFSet.{0} := extension A.P (A.G x)

def RandomModel.E (x y : Cantor) : Prop :=
  x ∈ R M ∧ y ∈ R M ∧ A.ext x = A.ext y

def RandomModel.InExt (x b : Cantor) : Prop := real b ∈ A.ext x

/-- The unreduced, simultaneous conclusion, with the original observation f. -/
def SourceInclusion (f : R N → R M) : Prop :=
  ∀ᵐ z ∂fairHaar, ∀ hz : z ∈ R N, ∀ b : Cantor, real b ∈ N → A.InExt (f ⟨z,hz⟩) b

/-- Precisely the four upstream working clauses. No truth clauses are fields
of a random model. -/
structure Truth (P : InternalForcing M) : Prop where
  eq : ∀ {G σ τ}, Generic P G → σ ∈ M → HereditaryName P σ → τ ∈ M → HereditaryName P τ → (val P G σ = val P G τ ↔ ∃ q ∈ G, AtomicForcesEq P q σ τ)
  mem : ∀ {G σ τ}, Generic P G → σ ∈ M → HereditaryName P σ → τ ∈ M → HereditaryName P τ → (val P G σ ∈ val P G τ ↔ ∃ q ∈ G, AtomicForcesMem P q σ τ)
  table : ∀ {τ}, τ ∈ M → HereditaryName P τ → groundMembershipTable P τ ∈ M
  read : ∀ {G τ}, Generic P G → τ ∈ M → HereditaryName P τ → ∀ p : P.Conditions, (p.val ∈ val P G τ ↔ ∃ q ∈ G, ZFSet.pair p.val q.val ∈ groundMembershipTable P τ)

theorem check_hn (P : InternalForcing M) (x : ZFSet.{0}) :
    HereditaryName P (checkName P x) := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    rw [HereditaryName]
    intro e he
    obtain ⟨y,hy,p,hp,rfl⟩ := (mem_checkName P x e).mp he
    exact ⟨_,⟨p,hp⟩,he,rfl,ih y hy⟩

theorem val_check (P : InternalForcing M) {G} (hg : Generic P G) (x : ZFSet.{0}) :
    val P G (checkName P x) = x := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    apply ZFSet.ext
    intro z
    rw [mem_val]
    constructor
    · rintro ⟨σ,p,h,_,rfl⟩
      obtain ⟨y,hy,q,_,he⟩ := (mem_checkName P _ _).mp h
      rwa [(pair_injective he).1,ih y hy]
    · intro hz
      obtain ⟨p,hp⟩ := hg.nonempty
      exact ⟨_,p,(mem_checkName P _ _).mpr ⟨z,hz,_,p.property,rfl⟩,hp,(ih z hz).symm⟩

end IU1082

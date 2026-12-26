import IUGeneric
import IUDecisions
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.Data.Nat.Pairing

/-!
# The ordinal consequence in §10.8.2

Countability is witnessed by a set of ordered pairs in the indicated model.
The real code below marks the domain of a partial enumeration on the diagonal,
including isolated points. Its other bits record the pullback of membership.
The preservation argument uses dyadic density specifically for fair-coin forcing.
-/
noncomputable section

namespace IU1082

open IUActualGroundForcing ZFSet MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical

theorem nat_omega (n : ℕ) : nat n ∈ ZFSet.omega := by
  induction n with
  | zero => simp [nat]
  | succ n ih =>
    rw [nat, Nat.cast_succ, Ordinal.toZFSet_add_one]
    exact ZFSet.omega_succ ih

private theorem nat_eq_mk (n : ℕ) : nat n = ZFSet.mk (PSet.ofNat n) := by
  induction n with
  | zero => rw [nat, Nat.cast_zero, Ordinal.toZFSet_zero]; rfl
  | succ n ih =>
    rw [nat, Nat.cast_succ, Ordinal.toZFSet_add_one]
    change insert (nat n) (nat n) = _
    rw [ih]
    rfl

/-- The indices range over the actual ZF ω. -/
theorem omega_eq_nat_range : ZFSet.omega = ZFSet.range nat := by
  apply ZFSet.ext
  intro z
  constructor
  · refine Quotient.inductionOn z ?_
    rintro x ⟨⟨n⟩,h⟩
    exact ZFSet.mem_range.mpr ⟨n,(nat_eq_mk n).trans (ZFSet.sound h).symm⟩
  · intro hz
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hz
    exact nat_omega n

/-- A graph with pairs (value, index). Repetitions of values are allowed. -/
structure Enumerates (a g : ZFSet.{0}) : Prop where
  typed : ∀ e ∈ g, ∃ x ∈ a, ∃ n : ℕ, e = pair x (nat n)
  onto : ∀ x ∈ a, ∃ n : ℕ, pair x (nat n) ∈ g
  single : ∀ {n : ℕ} {x y}, pair x (nat n) ∈ g → pair y (nat n) ∈ g → x = y

/-- An internal partial enumeration by the von Neumann naturals. -/
def Counted (M a : ZFSet.{0}) : Prop := ∃ g ∈ M, Enumerates a g

structure FirstUncountable (M a : ZFSet.{0}) : Prop where
  ground : a ∈ M
  ord : a.IsOrdinal
  large : ¬Counted M a
  small : ∀ x ∈ a, Counted M x

namespace Counted

def records (a g : ZFSet.{0}) (i j : ℕ) : Prop :=
  ∃ x ∈ a, ∃ y ∈ a, pair x (nat i) ∈ g ∧ pair y (nat j) ∈ g ∧ (i = j ∨ x ∈ y)

def bits (a g : ZFSet.{0}) : Cantor := fun n =>
  decide (records a g (Nat.unpair n).1 (Nat.unpair n).2)

def edge (b : Cantor) (i j : ℕ) : Prop := i ≠ j ∧ b (Nat.pair i j) = true

def marked (b : Cantor) (i : ℕ) : Prop := b (Nat.pair i i) = true

/-- The set-valued recursion on the relation coded by the real. -/
def collapse (b : Cantor) (h : WellFounded (edge b)) : ℕ → ZFSet.{0} :=
  h.fix fun i rec => ZFSet.range fun j : {j // edge b j i} => rec j.val j.property

theorem collapse_mem (b : Cantor) (h : WellFounded (edge b)) (i : ℕ) (z : ZFSet.{0}) :
    z ∈ collapse b h i ↔ ∃ j, edge b j i ∧ collapse b h j = z := by
  unfold collapse
  rw [WellFounded.fix_eq, ZFSet.mem_range]
  exact ⟨fun ⟨j, hj⟩ => ⟨j.val, j.property, hj⟩, fun ⟨j,hj,he⟩ => ⟨⟨j,hj⟩,he⟩⟩

def collapsedGraph (b : Cantor) (h : WellFounded (edge b)) : ZFSet.{0} :=
  ZFSet.range fun i : {i // marked b i} => pair (collapse b h i.val) (nat i.val)

variable {a g : ZFSet.{0}} {i j : ℕ}

theorem bits_true : bits a g (Nat.pair i j) = true ↔ records a g i j := by
  simp only [bits, Nat.unpair_pair, decide_eq_true_eq]

theorem marked_iff : marked (bits a g) i ↔ ∃ x ∈ a, pair x (nat i) ∈ g := by
  rw [marked, bits_true]
  exact ⟨fun ⟨x,hx,_,_,he,_⟩ => ⟨x,hx,he⟩, fun ⟨x,hx,he⟩ =>
      ⟨x,hx,x,hx,he,he,Or.inl rfl⟩⟩

theorem edge_iff (hg : Enumerates a g) :
    edge (bits a g) i j ↔
      ∃ x ∈ a, ∃ y ∈ a, pair x (nat i) ∈ g ∧ pair y (nat j) ∈ g ∧ x ∈ y := by
  rw [edge, bits_true]
  constructor
  · rintro ⟨hne,x,hx,y,hy,hi,hj,h⟩
    exact ⟨x,hx,y,hy,hi,hj,h.resolve_left hne⟩
  · rintro ⟨x,hx,y,hy,hi,hj,h⟩
    refine ⟨?_,x,hx,y,hy,hi,hj,Or.inr h⟩
    rintro rfl
    exact mem_irrefl y ((hg.single hi hj) ▸ h)

theorem bits_wf (hg : Enumerates a g) : WellFounded (edge (bits a g)) := by
  have aux (x : ZFSet.{0}) : ∀ i : ℕ, pair x (nat i) ∈ g → Acc (edge (bits a g)) i := by
    induction x using ZFSet.inductionOn with
    | h x ih =>
      intro i hi
      refine Acc.intro _ fun j hij => ?_
      obtain ⟨y,_,z,_,hj,hz,hy⟩ := (edge_iff hg).mp hij
      exact ih y ((hg.single hz hi) ▸ hy) j hj
  refine ⟨fun i => Acc.intro _ fun j hij => ?_⟩
  obtain ⟨y,_,_,_,hj,_⟩ := (edge_iff hg).mp hij
  exact aux y j hj

theorem collapse_eq (ha : a.IsOrdinal) (hg : Enumerates a g) (x : ZFSet.{0}) (hx : x ∈ a)
    (hi : pair x (nat i) ∈ g) : collapse (bits a g) (bits_wf hg) i = x := by
  induction x using ZFSet.inductionOn generalizing i with
  | h x ih =>
    apply ZFSet.ext
    intro y
    rw [collapse_mem]
    constructor
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨z,hz,w,_,hez,hew,hw⟩ := (edge_iff hg).mp hj
      have hzx : z ∈ x := (hg.single hew hi) ▸ hw
      rw [ih z hzx hz hez]
      exact hzx
    · intro hy
      have hya := ha.mem_trans hy hx
      obtain ⟨j,hj⟩ := hg.onto y hya
      exact ⟨j,(edge_iff hg).mpr ⟨y,hya,x,hx,hj,hi,hy⟩,ih y hy hya hj⟩

theorem collapsed_enumerates (ha : a.IsOrdinal) (hg : Enumerates a g) :
    Enumerates a (collapsedGraph (bits a g) (bits_wf hg)) := by
  constructor
  · intro e he
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp he
    obtain ⟨x,hx,h⟩ := marked_iff.mp i.property
    exact ⟨x,hx,i.val,congrArg (fun z => pair z (nat i.val)) (collapse_eq ha hg x hx h)⟩
  · intro x hx
    obtain ⟨i,hi⟩ := hg.onto x hx
    refine ⟨i,ZFSet.mem_range.mpr ⟨⟨i,marked_iff.mpr ⟨x,hx,hi⟩⟩,?_⟩⟩
    exact congrArg (fun z => pair z (nat i)) (collapse_eq ha hg x hx hi)
  · intro n x y hx hy
    obtain ⟨i,hi⟩ := ZFSet.mem_range.mp hx
    obtain ⟨j,hj⟩ := ZFSet.mem_range.mp hy
    obtain ⟨rfl,ei⟩ := pair_inj.mp hi
    obtain ⟨rfl,ej⟩ := pair_inj.mp hj
    rw [nat_injective (ei.trans ej.symm)]

/-- The internal recursion equation uses only the real as a set, membership,
pairing, and natural-number arithmetic. Unmarked indices never occur. -/
structure RecursionGraph (c d : ZFSet.{0}) : Prop where
  typed : ∀ e ∈ d, ∃ i : ℕ, nat (Nat.pair i i) ∈ c ∧ ∃ x, e = pair x (nat i)
  total : ∀ i, nat (Nat.pair i i) ∈ c → ∃ x, pair x (nat i) ∈ d
  step : ∀ i x, pair x (nat i) ∈ d → ∀ y, y ∈ x ↔
    ∃ j, j ≠ i ∧ nat (Nat.pair j i) ∈ c ∧ pair y (nat j) ∈ d

/-- The single instance of well-founded recursion in the target extension.
All its parameters belong to that extension. -/
def Recursion (M : ZFSet.{0}) : Prop :=
  ∀ c ∈ M, WellFounded (fun i j => i ≠ j ∧ nat (Nat.pair i j) ∈ c) →
    ∃ d ∈ M, RecursionGraph c d

/-- Prove agreement with the external well-founded collapse by induction.
In particular there is no assumption that the type of the coded order is
computed correctly, or even that its values are ordinals. -/
theorem RecursionGraph.absolute {d : ZFSet.{0}} (hg : Enumerates a g)
    (H : RecursionGraph (real (bits a g)) d) (i : ℕ) (x : ZFSet.{0})
    (hx : pair x (nat i) ∈ d) : x = collapse (bits a g) (bits_wf hg) i := by
  induction i using (bits_wf hg).induction generalizing x with
  | h i ih =>
    apply ZFSet.ext
    intro y
    rw [H.step i x hx, collapse_mem]
    constructor
    · rintro ⟨j,hj,hm,hy⟩
      have e : edge (bits a g) j i := ⟨hj,(mem_real _ _).mp hm⟩
      exact ⟨j,e,(ih j e y hy).symm⟩
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨z,hz,_,_,he,_⟩ := (edge_iff hg).mp hj
      have hm : marked (bits a g) j := marked_iff.mpr ⟨z,hz,he⟩
      obtain ⟨t,ht⟩ := H.total j ((mem_real _ _).mpr hm)
      exact ⟨j,hj.1,(mem_real _ _).mpr hj.2,(ih j hj t ht) ▸ ht⟩

theorem RecursionGraph.eq {d : ZFSet.{0}} (hg : Enumerates a g)
    (H : RecursionGraph (real (bits a g)) d) :
    d = collapsedGraph (bits a g) (bits_wf hg) := by
  apply ZFSet.ext
  intro e
  rw [collapsedGraph, ZFSet.mem_range]
  constructor
  · intro he
    obtain ⟨i,hm,x,rfl⟩ := H.typed e he
    exact ⟨⟨i,(mem_real _ _).mp hm⟩,
      congrArg (fun z => pair z (nat i)) (H.absolute hg i x he).symm⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨x,he⟩ := H.total i.val ((mem_real _ _).mpr i.property)
    exact (H.absolute hg _ x he) ▸ he

/-- Separation on ω, with parameters a and g. -/
def relationIndices (a g : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.omega.sep fun z => ∃ i j, z = nat (Nat.pair i j) ∧ records a g i j

def Coding (M : ZFSet.{0}) : Prop :=
  ∀ {a g}, a ∈ M → g ∈ M → relationIndices a g ∈ M

theorem relationIndices_eq (a g : ZFSet.{0}) : relationIndices a g = real (bits a g) := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨_,i,j,rfl,h⟩ := mem_sep.mp hz
    exact (mem_real _ _).mpr (bits_true.mpr h)
  · intro hz
    obtain ⟨⟨n,hn⟩,rfl⟩ := ZFSet.mem_range.mp hz
    obtain ⟨⟨i,j⟩,rfl⟩ := Nat.pairEquiv.surjective n
    exact mem_sep.mpr ⟨nat_omega _,i,j,rfl,bits_true.mp hn⟩

theorem transfer {N W : ZFSet.{0}} (C : Coding N) (D : Recursion W)
    (incl : ∀ b, real b ∈ N → real b ∈ W) (ha : a.IsOrdinal) (haN : a ∈ N)
    (hc : Counted N a) : Counted W a := by
  obtain ⟨g,hgN,hg⟩ := hc
  have wf : WellFounded (fun i j => i ≠ j ∧ nat (Nat.pair i j) ∈ real (bits a g)) := by
    simp only [mem_real]
    exact bits_wf hg
  have hc := C haN hgN
  rw [relationIndices_eq] at hc
  obtain ⟨d,hd,H⟩ := D _ (incl _ hc) wf
  rw [H.eq hg] at hd
  exact ⟨_,hd,collapsed_enumerates ha hg⟩

end Counted

namespace RandomOrdinal

variable {M : ZFSet.{0}} (A : RandomModel M)

/-- An atomic witness at this condition or a weaker one. -/
def witness (τ x : ZFSet.{0}) (n : ℕ) (p : A.P.Conditions) : Prop :=
  ∃ r, A.P.le p r ∧ AtomicForcesMem A.P r (checkName A.P (pair x (nat n))) τ

/-- A competing value at the same index. -/
def rival (a τ x : ZFSet.{0}) (n : ℕ) (p : A.P.Conditions) : Prop :=
  ∃ y ∈ a, y ≠ x ∧ witness A τ y n p

def decideRival (a τ x : ZFSet.{0}) (n : ℕ) : ZFSet.{0} :=
  A.P.carrier.sep fun z => ∃ h : z ∈ A.P.carrier,
    rival A a τ x n ⟨z,h⟩ ∨ ∀ q, A.P.le q ⟨z,h⟩ → ¬rival A a τ x n q

def assigned (a τ x : ZFSet.{0}) (n k : ℕ) : Prop :=
  ∃ p, Dyadic.majority (A.rep p).denote k ∧ witness A τ x n p ∧
    ∀ q, A.P.le q p → ¬rival A a τ x n q

/-- Separation on a × ω. This contains all assignments, with no choice of
a maximal antichain and no use of the generic filter. -/
def assignments (a τ : ZFSet.{0}) : ZFSet.{0} :=
  pairSep (fun x z => ∃ n k, z = nat (Nat.pair n k) ∧ assigned A a τ x n k)
    a ZFSet.omega

theorem decide_dense (a τ x : ZFSet.{0}) (n : ℕ) (p : A.P.Conditions) :
    ∃ q, A.P.le q p ∧ q.val ∈ decideRival A a τ x n := by
  by_cases h : ∃ q, A.P.le q p ∧ rival A a τ x n q
  · obtain ⟨q,hq,hr⟩ := h
    exact ⟨q,hq,mem_sep.mpr ⟨q.property,q.property,Or.inl hr⟩⟩
  · exact ⟨p,A.P.refl p,mem_sep.mpr ⟨p.property,p.property,Or.inr
      (fun q hq hr => h ⟨q,hq,hr⟩)⟩⟩

/-- A shared numerical cylinder label supplies a common strengthening directly
in the ground forcing, by taking the meet of the two positive codes. -/
theorem majority_compatible {p q : A.P.Conditions} {k : ℕ}
    (hp : Dyadic.majority (A.rep p).denote k) (hq : Dyadic.majority (A.rep q).denote k) :
    ∃ s, A.P.le s p ∧ A.P.le s q := by
  have hpos : fairHaar ((A.rep p).meet (A.rep q)).denote ≠ 0 := by
    rw [Code.denote_meet]
    exact Dyadic.intersect (A.rep q).measurable hp hq
  obtain ⟨s,hs⟩ := A.all _ (A.meet_mem (A.ground p) (A.ground q)) hpos
  refine ⟨s,(A.order _ _).mpr ?_,(A.order _ _).mpr ?_⟩
  · rw [hs, Code.denote_meet, Set.sdiff_eq_empty.mpr Set.inter_subset_left, measure_empty]
  · rw [hs, Code.denote_meet, Set.sdiff_eq_empty.mpr Set.inter_subset_right, measure_empty]

theorem assigned_unique {a τ x y : ZFSet.{0}} {n k : ℕ} (hy : y ∈ a)
    (hx' : assigned A a τ x n k) (hy' : assigned A a τ y n k) : x = y := by
  obtain ⟨p,hp,_,hs⟩ := hx'
  obtain ⟨q,hq,⟨r,hr,hf⟩,_⟩ := hy'
  obtain ⟨s,hsp,hsq⟩ := majority_compatible A hp hq
  by_contra h
  exact hs s hsp ⟨y,hy,Ne.symm h,r,A.P.trans hsq hr,hf⟩

theorem mem_assignments {a τ x z : ZFSet.{0}} :
    pair x z ∈ assignments A a τ ↔ x ∈ a ∧
      ∃ n k, z = nat (Nat.pair n k) ∧ assigned A a τ x n k := by
  rw [assignments, mem_pairSep]
  constructor
  · rintro ⟨y,hy,w,_,he,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp he
    exact ⟨hy,h⟩
  · rintro ⟨hx,n,k,rfl,h⟩
    exact ⟨x,hx,_,nat_omega _,rfl,n,k,rfl,h⟩

theorem mem_val_iff (T : Truth A.P) {τ x : ZFSet.{0}} {G : Set A.P.Conditions}
    (hG : Generic A.P G) (hτ : τ ∈ M) (ht : HereditaryName A.P τ) (hx : x ∈ M)
    (n : ℕ) :
    pair x (nat n) ∈ val A.P G τ ↔ ∃ p ∈ G, witness A τ x n p := by
  have hp := A.base.pair hx (A.nat_mem n)
  have h := T.mem hG (A.check_mem hp) (check_hn A.P _) hτ ht
  rw [val_check A.P hG] at h
  rw [h]
  constructor
  · rintro ⟨p,hp',ht'⟩
    exact ⟨p,hp',p,A.P.refl p,ht'⟩
  · rintro ⟨p,hp',q,hq,ht'⟩
    exact ⟨q,hG.upward hp' hq,ht'⟩

end RandomOrdinal

variable {M N : ZFSet.{0}} {A : RandomModel M} {B : RandomModel N}

namespace RandomOrdinal.Formula

/- These formulas use only parameters from the transitive set. The check
name is accessed through a valid recursion graph in the model and forcing
membership through the producer's relativized membership formula. -/
def test (M C O τ x i p : ZFSet.{0}) : Prop :=
  ∃ r ∈ C, pair p r ∈ O ∧ ∃ F ∈ M, CheckFormula.Valid M C F ∧
    ∃ w ∈ M, pair (pair x i) w ∈ F ∧ DecisionFormula.Member M C O r w τ

def other (M C O a τ x i p : ZFSet.{0}) : Prop :=
  ∃ y ∈ a, y ≠ x ∧ test M C O τ y i p

def clear (M C O a τ x i p : ZFSet.{0}) : Prop :=
  ∀ q ∈ C, pair q p ∈ O → ¬ other M C O a τ x i q

def decision (M C O a τ x i p : ZFSet.{0}) : Prop :=
  other M C O a τ x i p ∨ clear M C O a τ x i p

def entry (M C O W D a τ z : ZFSet.{0}) : Prop :=
  ∃ x ∈ a, ∃ m ∈ W, z = pair x m ∧ ∃ i ∈ W, ∃ p ∈ C,
    pair (pair p i) m ∈ D ∧ test M C O τ x i p ∧ clear M C O a τ x i p

/-- The ground table of strict comparisons with a half-cylinder, indexed by
an ordinary pair of naturals. This table is independent of names and ordinals. -/
def Labels (A : RandomModel M) (D : ZFSet.{0}) : Prop :=
  ∀ p n z, pair (pair p.val (nat n)) z ∈ D ↔
    ∃ k, z = nat (Nat.pair n k) ∧ Dyadic.majority (A.rep p).denote k

variable (A : RandomModel M) (H : EqFragment M) {a τ x : ZFSet.{0}}

include H in
theorem test_iff (hτ : τ ∈ M) (hx : x ∈ M) (n : ℕ) (p : A.P.Conditions) :
    test M A.P.carrier A.P.orderCode τ x (nat n) p.val ↔ witness A τ x n p := by
  constructor
  · rintro ⟨r,hr,hpr,F,_,hF,w,hw,he,hm⟩
    have h := (DecisionFormula.member_iff A.P H ⟨r,hr⟩ hw hτ).mp hm
    rw [CheckFormula.value_eq A.P A.base hF he] at h
    exact ⟨⟨r,hr⟩,hpr,h⟩
  · rintro ⟨r,hpr,hm⟩
    have hp := A.base.pair hx (A.nat_mem n)
    obtain ⟨F,hF,hc⟩ := checkGraph A.P H.toCheckFragment hp
    exact ⟨_,r.property,hpr,F,hF,hc.1,_,A.check_mem hp,CheckFormula.canonical A.P A.base hc,
      (DecisionFormula.member_iff A.P H r (A.check_mem hp) hτ).mpr hm⟩

include H in
theorem other_iff (ha : a ∈ M) (hτ : τ ∈ M) (x : ZFSet.{0}) (n : ℕ) (p : A.P.Conditions) :
    other M A.P.carrier A.P.orderCode a τ x (nat n) p.val ↔ rival A a τ x n p := by
  constructor
  · rintro ⟨y,hy,hne,h⟩
    exact ⟨y,hy,hne,(test_iff A H hτ (A.P.down ha hy) n p).mp h⟩
  · rintro ⟨y,hy,hne,h⟩
    exact ⟨y,hy,hne,(test_iff A H hτ (A.P.down ha hy) n p).mpr h⟩

include H in
theorem clear_iff (ha : a ∈ M) (hτ : τ ∈ M) (x : ZFSet.{0}) (n : ℕ) (p : A.P.Conditions) :
    clear M A.P.carrier A.P.orderCode a τ x (nat n) p.val ↔
      ∀ q, A.P.le q p → ¬rival A a τ x n q :=
  ⟨fun h q hq hr => h _ q.property hq ((other_iff A H ha hτ x n q).mpr hr),
   fun h q hq hqp hr => h ⟨q,hq⟩ hqp ((other_iff A H ha hτ x n ⟨q,hq⟩).mp hr)⟩

include H in
theorem decision_iff (ha : a ∈ M) (hτ : τ ∈ M) (x : ZFSet.{0}) (n : ℕ) (p : A.P.Conditions) :
    decision M A.P.carrier A.P.orderCode a τ x (nat n) p.val ↔
      p.val ∈ decideRival A a τ x n := by
  rw [decision,other_iff A H ha hτ x n p,clear_iff A H ha hτ x n p,decideRival,mem_sep]
  exact ⟨fun h => ⟨p.property,p.property,h⟩,fun ⟨_,_,h⟩ => h⟩

include H in
theorem entry_iff (ha : a ∈ M) (hτ : τ ∈ M) {D : ZFSet.{0}} (hD : Labels A D)
    (z : ZFSet.{0}) :
    entry M A.P.carrier A.P.orderCode ZFSet.omega D a τ z ↔ z ∈ assignments A a τ := by
  constructor
  · rintro ⟨x,hx,m,_,rfl,i,hi,p,hp,hl,ht,hs⟩
    rw [omega_eq_nat_range] at hi
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hi
    obtain ⟨k,rfl,hk⟩ := (hD ⟨p,hp⟩ n m).mp hl
    exact (mem_assignments A).mpr ⟨hx,n,k,rfl,⟨p,hp⟩,hk,
      (test_iff A H hτ (A.P.down ha hx) n ⟨p,hp⟩).mp ht,
      (clear_iff A H ha hτ x n ⟨p,hp⟩).mp hs⟩
  · intro hz
    obtain ⟨x,hx,m,hm,rfl,n,k,rfl,p,hk,ht,hs⟩ := mem_pairSep.mp hz
    exact ⟨x,hx,_,hm,rfl,_,nat_omega n,_,p.property,(hD p n _).mpr ⟨k,rfl,hk⟩,
      (test_iff A H hτ (A.P.down ha hx) n p).mpr ht,(clear_iff A H ha hτ x n p).mpr hs⟩

end RandomOrdinal.Formula

open RandomOrdinal.Formula

/-- Additional finite-fragment operations for the ordinal argument. The two
separation instances have only membership formulas on ground sets. The
strict fair-coin comparison table is the analytic absoluteness requirement.
The recursion instance in the extension specifies local graph equations. -/
structure OrdinalFragment (A : RandomModel M) : Prop where
  omega_one : ∃ a, FirstUncountable M a
  coding : Counted.Coding M
  checks : EqFragment M
  labels : ∃ D ∈ M, Labels A D
  sepDecision : ∀ a ∈ M, ∀ τ ∈ M, ∀ x ∈ M, ∀ i ∈ M,
    DecisionFormula.Separate M A.P.carrier (decision M A.P.carrier A.P.orderCode a τ x i)
  sepEntry : ∀ D ∈ M, ∀ a ∈ M, ∀ τ ∈ M, DecisionFormula.Separate M (prod a ZFSet.omega)
    (entry M A.P.carrier A.P.orderCode ZFSet.omega D a τ)
  recursion : ∀ {x}, x ∈ R M → Counted.Recursion (A.ext x)

/-- The natural numbers themselves are available by domain replacement on
the already internal identity graph. -/
theorem OrdinalFragment.omega_mem (F : OrdinalFragment A) : ZFSet.omega ∈ M := by
  obtain ⟨U,hU,hu⟩ := F.checks.domain _ A.id_mem (by
    intro e he
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp he
    refine ⟨_,A.nat_mem i,⟨_,A.nat_mem i,rfl⟩,?_⟩
    rintro y _ ⟨w,_,h⟩
    exact (pair_inj.mp h).1.symm)
  rw [omega_eq_nat_range]
  suffices U = ZFSet.range nat by rwa [← this]
  refine ZFSet.ext fun z => ?_
  constructor
  · intro hz
    obtain ⟨e,he,w,_,h⟩ := (hu _ (A.P.down hU hz)).mp hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp he
    exact ZFSet.mem_range.mpr ⟨i,(pair_inj.mp h).1⟩
  · intro hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
    exact (hu _ (A.nat_mem i)).mpr ⟨_,ZFSet.mem_range_self i,_,A.nat_mem i,rfl⟩

theorem OrdinalFragment.decisions (F : OrdinalFragment A) {a τ x} (ha : a ∈ M)
    (hτ : τ ∈ M) (hx : x ∈ a) (n : ℕ) : RandomOrdinal.decideRival A a τ x n ∈ M := by
  obtain ⟨d,hd,hs⟩ := F.sepDecision a ha τ hτ x (A.P.down ha hx) _ (A.nat_mem n)
  suffices d = RandomOrdinal.decideRival A a τ x n by rwa [← this]
  refine ZFSet.ext fun p => ?_
  constructor
  · intro hp
    obtain ⟨hc,h⟩ := (hs p (A.P.down hd hp)).mp hp
    exact (decision_iff A F.checks ha hτ x n ⟨p,hc⟩).mp h
  · intro hp
    have hc : p ∈ A.P.carrier := (mem_sep.mp hp).1
    exact (hs p (A.P.down A.P.carrier_mem hc)).mpr
      ⟨hc,(decision_iff A F.checks ha hτ x n ⟨p,hc⟩).mpr hp⟩

theorem OrdinalFragment.separation (F : OrdinalFragment A) {a τ} (ha : a ∈ M)
    (hτ : τ ∈ M) : RandomOrdinal.assignments A a τ ∈ M := by
  obtain ⟨D,hD,hL⟩ := F.labels
  obtain ⟨d,hd,hs⟩ := F.sepEntry D hD a ha τ hτ
  suffices d = RandomOrdinal.assignments A a τ by rwa [← this]
  refine ZFSet.ext fun z => ?_
  rw [← entry_iff A F.checks ha hτ hL z]
  constructor
  · exact fun hz => ((hs z (A.P.down hd hz)).mp hz).2
  · intro hz
    have h := hz
    obtain ⟨x,hx,m,hm,he,_⟩ := h
    have hp := mem_prod.mpr ⟨x,hx,m,hm,he⟩
    exact (hs z (A.P.down (A.base.prod ha F.omega_mem) hp)).mpr ⟨hp,hz⟩

namespace RandomOrdinal

theorem assigned_exists (F : OrdinalFragment A) (T : Truth A.P) {a τ : ZFSet.{0}}
    (ha : a ∈ M) (hτ : τ ∈ M) (ht : HereditaryName A.P τ) {G : Set A.P.Conditions}
    (hG : Generic A.P G) (he : Enumerates a (val A.P G τ)) {x} (hx : x ∈ a) :
    ∃ n k, assigned A a τ x n k := by
  obtain ⟨n,hn⟩ := he.onto x hx
  obtain ⟨p,hp,hp'⟩ := (mem_val_iff A T hG hτ ht (A.P.down ha hx) n).mp hn
  obtain ⟨q,hq,hq'⟩ := hG.meets (F.decisions ha hτ hx n) sep_subset
    (decide_dense A a τ x n)
  obtain ⟨_,_,hr | hs⟩ := mem_sep.mp hq'
  · obtain ⟨y,hy,hne,hry⟩ := hr
    exact (hne (he.single ((mem_val_iff A T hG hτ ht (A.P.down ha hy) n).mpr
      ⟨q,hq,hry⟩) hn)).elim
  · obtain ⟨s,_,hsp,hsq⟩ := hG.directed hp hq
    obtain ⟨k,hk⟩ := Dyadic.exists_majority (A.rep s).measurable (A.pos s)
    obtain ⟨r,hpr,hr⟩ := hp'
    exact ⟨n,k,s,hk,⟨r,A.P.trans hsp hpr,hr⟩,fun t hts => hs t (A.P.trans hts hsq)⟩

/-- Every internally enumerated ground set in a random extension already has
a ground enumeration. The witness is a single graph defined from the name. -/
theorem counted_ground (F : OrdinalFragment A) (T : Truth A.P) {a : ZFSet.{0}}
    (ha : a ∈ M) {z : Cantor} (hz : z ∈ R M) (hc : Counted (A.ext z) a) : Counted M a := by
  obtain ⟨g,hg,he⟩ := hc
  obtain ⟨⟨⟨τ,hτ⟩,ht⟩,rfl⟩ := ZFSet.mem_range.mp hg
  refine ⟨assignments A a τ,F.separation ha hτ,?_⟩
  constructor
  · intro e h
    obtain ⟨x,hx,_,_,rfl,n,k,rfl,_⟩ := mem_pairSep.mp h
    exact ⟨x,hx,Nat.pair n k,rfl⟩
  · intro x hx
    obtain ⟨n,k,hk⟩ := assigned_exists F T ha hτ ht (A.generic hz) he hx
    exact ⟨Nat.pair n k,(mem_assignments A).mpr ⟨hx,n,k,rfl,hk⟩⟩
  · intro m x y hx hy
    obtain ⟨_,n,k,ex,hx'⟩ := (mem_assignments A).mp hx
    obtain ⟨hya,n',k',ey,hy'⟩ := (mem_assignments A).mp hy
    obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp (nat_injective (ex.symm.trans ey))
    exact assigned_unique A hya hx' hy'

end RandomOrdinal

/-- Preservation as a statement about the very same von Neumann ordinal. -/
theorem random_preserves_omegaOne (F : OrdinalFragment A) (T : Truth A.P)
    {a : ZFSet.{0}} (ha : FirstUncountable M a) {z : Cantor} (hz : z ∈ R M) :
    FirstUncountable (A.ext z) a := by
  refine ⟨A.ground_subset hz ha.ground,ha.ord,
    fun hc => ha.large (RandomOrdinal.counted_ground F T ha.ground hz hc),?_⟩
  intro x hx
  obtain ⟨g,hg,he⟩ := ha.small x hx
  exact ⟨g,A.ground_subset hz hg,he⟩

/-- A single actual random extension containing the source reals suffices. -/
theorem omegaOne_le {a b : ZFSet.{0}} (FA : OrdinalFragment A) (FB : OrdinalFragment B)
    (T : Truth A.P) (ha : FirstUncountable M a) (hb : FirstUncountable N b)
    {x : Cantor} (hx : x ∈ R M) (h : ∀ c, real c ∈ N → real c ∈ A.ext x) : b ⊆ a := by
  apply (ha.ord.notMem_iff_subset hb.ord).mp
  intro hab
  apply (random_preserves_omegaOne FA T ha hx).large
  exact Counted.transfer FB.coding (FA.recursion hx) h ha.ord
    (B.P.down hb.ground hab) (hb.small a hab)

theorem FirstUncountable.unique {a b : ZFSet.{0}} (ha : FirstUncountable M a)
    (hb : FirstUncountable M b) : a = b := by
  rcases ha.ord.mem_trichotomous hb.ord with h | h | h
  · exact (ha.large (hb.small a h)).elim
  · exact h
  · exact (hb.large (ha.small b h)).elim

/-- The same inequality for the corresponding Lean ordinals. -/
theorem omegaOne_rank_le {a b : ZFSet.{0}} (FA : OrdinalFragment A) (FB : OrdinalFragment B)
    (T : Truth A.P) (ha : FirstUncountable M a) (hb : FirstUncountable N b)
    {x : Cantor} (hx : x ∈ R M) (h : ∀ c, real c ∈ N → real c ∈ A.ext x) :
    b.rank ≤ a.rank :=
  (hb.ord.rank_le_iff_subset ha.ord).mpr (omegaOne_le FA FB T ha hb hx h)

end IU1082

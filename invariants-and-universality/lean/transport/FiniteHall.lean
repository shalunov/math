module

public import MathlibExt.Combinatorics.Graph.MaxFlowMinCut
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite weighted Hall--Strassen: the $W=1$ slice

This is the matrix (finite discrete) theorem, not a claim about
measurable families or general Borel relations.

The sole external proof input is MaxFlowMinCut from ATLAS,
commit 035e1808ca0c8983682b74153a02628d616d77ce
(MathlibExt/Combinatorics/Graph/MaxFlowMinCut.lean,
blob c13eb73882e3a6a8221c158a4e37c823b139d5da; Apache-2.0).
Retain its original header and license if extracting that file.
-/

public section
open scoped BigOperators Classical

namespace InvariantsUniversality.Transport.FiniteHall

open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A nonnegative matrix supported on E and within the given real row and column budgets. -/
structure IsSubplan (a : X → ℝ) (b : Y → ℝ) (E : X → Y → Prop)
    (p : X → Y → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ p x y
  off : ∀ x y, ¬ E x y → p x y = 0
  row_le : ∀ x, (∑ y, p x y) ≤ a x
  col_le : ∀ y, (∑ x, p x y) ≤ b y

def mass (p : X → Y → ℝ) : ℝ := ∑ x, ∑ y, p x y

/-- A vertex cover of the allowed cells, not of the entire product. -/
def IsCover (E : X → Y → Prop) (A : Finset X) (B : Finset Y) : Prop :=
  ∀ x y, E x y → x ∈ A ∨ y ∈ B

def coverCost (a : X → ℝ) (b : Y → ℝ) (A : Finset X) (B : Finset Y) : ℝ :=
  (∑ x ∈ A, a x) + ∑ y ∈ B, b y

private theorem sum_gate {T : Type*} [Fintype T] (S : Finset T) (h : T → ℝ) :
    (∑ z ∈ S, h z) = ∑ z, if z ∈ S then h z else 0 := by
  classical
  have hS : Finset.univ.filter (fun z => z ∈ S) = S := by ext z; simp
  calc
    _ = ∑ z ∈ Finset.univ.filter (fun z => z ∈ S), h z := by rw [hS]
    _ = _ := by rw [Finset.sum_filter]

theorem mass_le_coverCost {a : X → ℝ} {b : Y → ℝ} {E : X → Y → Prop}
    {p : X → Y → ℝ} (hp : IsSubplan a b E p) {A : Finset X} {B : Finset Y}
    (hcover : IsCover E A B) : mass p ≤ coverCost a b A B := by
  classical
  let r : X → Y → ℝ := fun x y => if x ∈ A then p x y else 0
  let c : X → Y → ℝ := fun x y => if y ∈ B then p x y else 0
  have hpt : ∀ x y, p x y ≤ r x y + c x y := by
    intro x y
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ B
      · simpa [r, c, hx, hy] using le_add_of_nonneg_right (a := p x y) (hp.nonneg x y)
      · simp [r, c, hx, hy]
    · by_cases hy : y ∈ B
      · simp [r, c, hx, hy]
      · have hn : ¬ E x y := fun h => (hcover x y h).elim hx hy
        simp [r, c, hx, hy, hp.off x y hn]
  have hr : (∑ x, ∑ y, r x y) = ∑ x ∈ A, ∑ y, p x y := by
    rw [sum_gate A]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ A <;> simp [r, hx]
  have hc : (∑ x, ∑ y, c x y) = ∑ y ∈ B, ∑ x, p x y := by
    rw [Finset.sum_comm, sum_gate B]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y ∈ B <;> simp [c, hy]
  calc
    mass p ≤ ∑ x, ∑ y, (r x y + c x y) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
    _ = (∑ x ∈ A, ∑ y, p x y) + ∑ y ∈ B, ∑ x, p x y := by
      simp_rw [Finset.sum_add_distrib]
      rw [hr, hc]
    _ ≤ coverCost a b A B :=
      add_le_add (Finset.sum_le_sum fun x _ => hp.row_le x)
        (Finset.sum_le_sum fun y _ => hp.col_le y)

private abbrev Node (X Y : Type*) := Bool ⊕ (X ⊕ Y)
private def source : Node X Y := .inl false
private def sink : Node X Y := .inl true
private def row (x : X) : Node X Y := .inr (.inl x)
private def col (y : Y) : Node X Y := .inr (.inr y)

private theorem sum_node (h : Node X Y → ℝ) :
    (∑ z, h z) = (h source + h sink) + ((∑ x, h (row x)) + ∑ y, h (col y)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [source, sink, row, col, add_comm (h (Sum.inl true)) (h (Sum.inl false))]

private def cap (a : X → ℝ) (b : Y → ℝ) (E : X → Y → Prop) [DecidableRel E]
    (L : ℝ) : Node X Y → Node X Y → ℝ
  | .inl false, .inr (.inl x) => a x
  | .inr (.inl x), .inr (.inr y) => if E x y then L else 0
  | .inr (.inr y), .inl true => b y
  | _, _ => 0

omit [Fintype X] [Fintype Y] in
private theorem cap_nonneg (a : X → ℝ) (b : Y → ℝ) (E : X → Y → Prop)
    [DecidableRel E] (L : ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y)
    (hL : 0 ≤ L) : ∀ u v, 0 ≤ cap a b E L u v := by
  rintro (u | x | y) (v | x' | y')
  all_goals try cases u
  all_goals try cases v
  all_goals simp [cap, ha, hb, hL, apply_ite (fun t : ℝ => 0 ≤ t)]

/-- Exact finite weighted cover and attained allowed mass, with arbitrary real nonnegative budgets,
including empty vertex sides and budgets of total mass zero. -/
theorem exists_subplan_cover (a : X → ℝ) (b : Y → ℝ) (E : X → Y → Prop)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y) :
    ∃ (p : X → Y → ℝ) (A : Finset X) (B : Finset Y),
      IsSubplan a b E p ∧ IsCover E A B ∧ mass p = coverCost a b A B := by
  classical
  let L : ℝ := (∑ x, a x) + 1
  have hL0 : 0 ≤ L := by
    dsimp [L]
    exact add_nonneg (Finset.sum_nonneg fun x _ => ha x) zero_le_one
  let C : Node X Y → Node X Y → ℝ := cap a b E L
  have hC : ∀ u v, 0 ≤ C u v := cap_nonneg a b E L ha hb hL0
  have hst : (source : Node X Y) ≠ sink := by simp [source, sink]
  obtain ⟨f, hf, _, _, S, hS, hcut⟩ := max_flow_min_cut C hC source sink hst
  have hs : source ∈ S := hS.1
  have ht : sink ∉ S := hS.2
  let p : X → Y → ℝ := fun x y => f (row x) (col y)
  have hzero (u v : Node X Y) (h : C u v = 0) : f u v = 0 :=
    le_antisymm (h ▸ hf.2.1 u v) (hf.1 u v)
  have hrow (x : X) : (∑ y, p x y) = f source (row x) := by
    have hh := hf.2.2 (row x) (by simp [row, source]) (by simp [row, sink])
    rw [sum_node (fun u => f u (row x)), sum_node (fun v => f (row x) v)] at hh
    simpa [p, hzero, C, cap, row, col, source, sink] using hh.symm
  have hcol (y : Y) : (∑ x, p x y) = f (col y) sink := by
    have hh := hf.2.2 (col y) (by simp [col, source]) (by simp [col, sink])
    rw [sum_node (fun u => f u (col y)), sum_node (fun v => f (col y) v)] at hh
    simpa [p, hzero, C, cap, row, col, source, sink] using hh
  have hp : IsSubplan a b E p :=
    ⟨fun x y => hf.1 (row x) (col y),
      fun x y h => hzero _ _ (by simp [C, cap, row, col, h]),
      fun x => (hrow x).le.trans (by simpa [C, cap, source, row] using hf.2.1 source (row x)),
      fun y => (hcol y).le.trans (by simpa [C, cap, col, sink] using hf.2.1 (col y) sink)⟩
  have hm : flowValue source f = mass p := by
    unfold flowValue mass
    simp_rw [hrow]
    rw [sum_node (fun v => f source v), sum_node (fun u => f u source)]
    simp [hzero, C, cap, source, sink, row, col]
  have hval : cutCapacity C S = mass p := hcut.symm.trans hm
  have hlower (u v : Node X Y) (hu : u ∈ S) (hv : v ∈ Finset.univ \ S) :
      C u v ≤ cutCapacity C S := by
    unfold cutCapacity
    exact (Finset.single_le_sum (fun z _ => hC u z) hv).trans
      (Finset.single_le_sum (fun z _ => Finset.sum_nonneg fun w _ => hC z w) hu)
  have hblock (x : X) (y : Y) (hx : row x ∈ S) (hy : col y ∉ S) : ¬ E x y := by
    intro hxy
    have hLo : L ≤ cutCapacity C S := by
      simpa [C, cap, row, col, hxy] using hlower (row x) (col y) hx (by simp [hy])
    have hmass : mass p ≤ ∑ x, a x := Finset.sum_le_sum fun x _ => hp.row_le x
    rw [hval] at hLo
    dsimp [L] at hLo
    linarith
  let A : Finset X := Finset.univ.filter (fun x => row x ∉ S)
  let B : Finset Y := Finset.univ.filter (fun y => col y ∈ S)
  have hAB : IsCover E A B := by
    intro x y hxy
    by_cases hx : row x ∈ S
    · have hy : col y ∈ S := by
        by_contra h
        exact hblock x y hx h hxy
      exact Or.inr (by simp [B, hy])
    · exact Or.inl (by simp [A, hx])
  let gate : Node X Y → Node X Y → ℝ :=
    fun u v => if u ∈ S ∧ v ∉ S then C u v else 0
  have hgate : cutCapacity C S = ∑ u, ∑ v, gate u v := by
    unfold cutCapacity
    rw [sum_gate S]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : u ∈ S
    · simp only [hu, ite_true]
      rw [sum_gate (Finset.univ \ S)]
      simp [gate, hu]
    · simp [gate, hu]
  have hsrcsum : (∑ v, gate source v) = ∑ x ∈ A, a x := by
    rw [sum_node]
    simp only [gate, hs, true_and]
    have hA (x : X) : x ∈ A ↔ row x ∉ S := by simp [A]
    simp [C, cap, source, sink, row, col]
    rw [sum_gate A]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : row x ∈ S
    · have hn : x ∉ A := fun h => (hA x).mp h hx
      simp [row] at hx
      simp [hx, hn]
    · have hp' : x ∈ A := (hA x).mpr hx
      simp [row] at hx
      simp [hx, hp']
  have hsinksum : (∑ v, gate sink v) = 0 := by simp [gate, ht]
  have hrowcol (x : X) (y : Y) : gate (row x) (col y) = 0 := by
    by_cases h : row x ∈ S ∧ col y ∉ S
    · have hn := hblock x y h.1 h.2
      simp only [gate, h]
      simp [C, cap, row, col, hn]
    · simp [gate, h]
  have hrowsum (x : X) : (∑ v, gate (row x) v) = 0 := by
    rw [sum_node]
    simp only [hrowcol, Finset.sum_const_zero]
    simp [gate, C, cap, source, sink, row]
  have hcolsum (y : Y) : (∑ v, gate (col y) v) = if col y ∈ S then b y else 0 := by
    rw [sum_node]
    simp only [gate, ht]
    simp [C, cap, source, sink, row, col]
    by_cases hy : (Sum.inr (Sum.inr y) : Node X Y) ∈ S <;> simp [hy]
  have hcost : cutCapacity C S = coverCost a b A B := by
    rw [hgate, sum_node, hsrcsum, hsinksum]
    simp only [hrowsum, Finset.sum_const_zero, add_zero, zero_add, hcolsum]
    unfold coverCost
    rw [sum_gate B]
    simp [B]
  exact ⟨p, A, B, hp, hAB, hval.symm.trans hcost⟩

/-- The exact finite neighbor set; no measurable projection or compactness is needed. -/
noncomputable def neighbors (E : X → Y → Prop) (S : Finset X) : Finset Y := by
  classical
  exact Finset.univ.filter (fun y => ∃ x ∈ S, E x y)

omit [Fintype X] in
theorem mem_neighbors (E : X → Y → Prop) (S : Finset X) (y : Y) :
    y ∈ neighbors E S ↔ ∃ x ∈ S, E x y := by
  classical
  simp [neighbors]

theorem deficient_cover (a : X → ℝ) (b : Y → ℝ) (E : X → Y → Prop)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y) :
    ∃ p : X → Y → ℝ, IsSubplan a b E p ∧
      (∀ q : X → Y → ℝ, IsSubplan a b E q → mass q ≤ mass p) ∧
      (∀ S : Finset X,
        (∑ x ∈ S, a x) - (∑ y ∈ neighbors E S, b y) ≤ (∑ x, a x) - mass p) ∧
      ∃ S : Finset X,
        (∑ x ∈ S, a x) - (∑ y ∈ neighbors E S, b y) = (∑ x, a x) - mass p := by
  classical
  obtain ⟨p, A, B, hp, hcover, hm⟩ := exists_subplan_cover a b E ha hb
  have hneigh (S : Finset X) : IsCover E (Finset.univ \ S) (neighbors E S) := by
    intro x y h
    by_cases hx : x ∈ S
    · exact Or.inr ((mem_neighbors E S y).mpr ⟨x, hx, h⟩)
    · exact Or.inl (by simp [hx])
  have hpart (S : Finset X) : (∑ x ∈ Finset.univ \ S, a x) + (∑ x ∈ S, a x) = ∑ x, a x :=
    Finset.sum_sdiff (Finset.subset_univ S)
  have hub (S : Finset X) :
      (∑ x ∈ S, a x) - (∑ y ∈ neighbors E S, b y) ≤ (∑ x, a x) - mass p := by
    have h := mass_le_coverCost hp (hneigh S)
    unfold coverCost at h
    linarith [hpart S]
  refine ⟨p, hp, fun q hq => (mass_le_coverCost hq hcover).trans hm.ge, hub, Finset.univ \ A, ?_⟩
  have hsubset : neighbors E (Finset.univ \ A) ⊆ B := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := (mem_neighbors E (Finset.univ \ A) y).mp hy
    exact (hcover x y hxy).resolve_left ((Finset.mem_sdiff.mp hx).2)
  have hb' : (∑ y ∈ neighbors E (Finset.univ \ A), b y) ≤ ∑ y ∈ B, b y :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun y _ _ => hb y)
  have h' := hpart A
  unfold coverCost at hm
  exact le_antisymm (hub _) (by linarith)


/-- The finite coupling matrix with the exact prescribed budgets on both sides. -/
structure IsFullPlan (a : X → ℝ) (b : Y → ℝ) (q : X → Y → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ q x y
  row_eq : ∀ x, (∑ y, q x y) = a x
  col_eq : ∀ y, (∑ x, q x y) = b y

/-- Preserve every existing entry and fill the residual product when total budgets match. -/
theorem exists_completion {a : X → ℝ} {b : Y → ℝ} {E : X → Y → Prop}
    {p : X → Y → ℝ} (hp : IsSubplan a b E p) (htotal : (∑ x, a x) = ∑ y, b y) :
    ∃ q : X → Y → ℝ, IsFullPlan a b q ∧ ∀ x y, p x y ≤ q x y := by
  classical
  let r : X → ℝ := fun x => a x - ∑ y, p x y
  let s : Y → ℝ := fun y => b y - ∑ x, p x y
  let d : ℝ := (∑ x, a x) - mass p
  have hr : ∀ x, 0 ≤ r x := fun x => sub_nonneg.mpr (hp.row_le x)
  have hs : ∀ y, 0 ≤ s y := fun y => sub_nonneg.mpr (hp.col_le y)
  have hsumr : (∑ x, r x) = d := by
    simp [r, d, mass, Finset.sum_sub_distrib]
  have hsump : (∑ y, ∑ x, p x y) = mass p := by
    unfold mass
    exact Finset.sum_comm
  have hsums : (∑ y, s y) = d := by
    rw [show (∑ y, s y) = (∑ y, b y) - ∑ y, ∑ x, p x y by
      simp [s, Finset.sum_sub_distrib], hsump, ← htotal]
  have hd_nonneg : 0 ≤ d := hsumr ▸ (Finset.sum_nonneg fun x _ => hr x)
  by_cases hd : d = 0
  · have hr0 (x : X) : r x = 0 := by
      have hle : r x ≤ ∑ x, r x :=
        Finset.single_le_sum (fun z _ => hr z) (Finset.mem_univ x)
      rw [hsumr, hd] at hle
      exact le_antisymm hle (hr x)
    have hs0 (y : Y) : s y = 0 := by
      have hle : s y ≤ ∑ y, s y :=
        Finset.single_le_sum (fun z _ => hs z) (Finset.mem_univ y)
      rw [hsums, hd] at hle
      exact le_antisymm hle (hs y)
    refine ⟨p, ⟨hp.nonneg, ?_, ?_⟩, fun _ _ => le_rfl⟩
    · intro x
      exact (sub_eq_zero.mp (hr0 x)).symm
    · intro y
      exact (sub_eq_zero.mp (hs0 y)).symm
  · let q : X → Y → ℝ := fun x y => p x y + r x * s y / d
    have hδ (x : X) (y : Y) : 0 ≤ r x * s y / d :=
      div_nonneg (mul_nonneg (hr x) (hs y)) hd_nonneg
    have hrows (x : X) : (∑ y, r x * s y / d) = r x := by
      calc
        _ = (r x * ∑ y, s y) / d := by
          simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
        _ = r x := by rw [hsums]; field_simp [hd]
    have hcols (y : Y) : (∑ x, r x * s y / d) = s y := by
      calc
        _ = ((∑ x, r x) * s y) / d := by
          simp only [div_eq_mul_inv, Finset.sum_mul]
        _ = s y := by rw [hsumr]; field_simp [hd]
    refine ⟨q, ⟨fun x y => add_nonneg (hp.nonneg x y) (hδ x y), ?_, ?_⟩,
      fun x y => le_add_of_nonneg_right (hδ x y)⟩
    · intro x
      change (∑ y, (p x y + r x * s y / d)) = a x
      rw [Finset.sum_add_distrib, hrows]
      dsimp [r]
      ring
    · intro y
      change (∑ x, (p x y + r x * s y / d)) = b y
      rw [Finset.sum_add_distrib, hcols]
      dsimp [s]
      ring

/-- Score of an exact coupling: mass on the allowed cells. -/
noncomputable def allowedPart (E : X → Y → Prop) (q : X → Y → ℝ) : X → Y → ℝ := by
  classical
  exact fun x y => if E x y then q x y else 0

theorem allowedPart_isSubplan {a : X → ℝ} {b : Y → ℝ} {E : X → Y → Prop}
    {q : X → Y → ℝ} (hq : IsFullPlan a b q) : IsSubplan a b E (allowedPart E q) := by
  classical
  have hle (x : X) (y : Y) : allowedPart E q x y ≤ q x y := by
    by_cases h : E x y <;> simp [allowedPart, h, hq.nonneg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases h : E x y <;> simp [allowedPart, h, hq.nonneg]
  · intro x y h
    simp [allowedPart, h]
  · intro x
    exact (Finset.sum_le_sum fun y _ => hle x y).trans (hq.row_eq x).le
  · intro y
    exact (Finset.sum_le_sum fun x _ => hle x y).trans (hq.col_eq y).le

/-- Finite deficient Hall--Strassen in exact-marginal coupling form.
At total mass 1 this is the literal probability formula; all budgets are real. -/
theorem deficient_strassen (a : X → ℝ) (b : Y → ℝ) (E : X → Y → Prop)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y) (htotal : (∑ x, a x) = ∑ y, b y) :
    ∃ q : X → Y → ℝ, IsFullPlan a b q ∧
      (∀ q' : X → Y → ℝ, IsFullPlan a b q' → mass (allowedPart E q') ≤ mass (allowedPart E q)) ∧
      (∀ S : Finset X, (∑ x ∈ S, a x) - (∑ y ∈ neighbors E S, b y) ≤
        (∑ x, a x) - mass (allowedPart E q)) ∧
      ∃ S : Finset X, (∑ x ∈ S, a x) - (∑ y ∈ neighbors E S, b y) =
        (∑ x, a x) - mass (allowedPart E q) := by
  classical
  obtain ⟨p, hp, hmax, hub, S, hS⟩ := deficient_cover a b E ha hb
  obtain ⟨q, hq, hle⟩ := exists_completion hp htotal
  have hle' (x : X) (y : Y) : p x y ≤ allowedPart E q x y := by
    by_cases h : E x y
    · simpa [allowedPart, h] using hle x y
    · simp [allowedPart, h, hp.off x y h]
  have hmatch : mass (allowedPart E q) = mass p :=
    le_antisymm (hmax _ (allowedPart_isSubplan hq))
      (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hle' x y)
  refine ⟨q, hq, ?_, ?_, S, ?_⟩
  · intro q' hq'
    rw [hmatch]
    exact hmax _ (allowedPart_isSubplan hq')
  · intro S'
    rw [hmatch]
    exact hub S'
  · rw [hmatch]
    exact hS

/-- Exact supported coupling iff every weighted Hall inequality holds. -/
theorem exists_supported_fullPlan_iff (a : X → ℝ) (b : Y → ℝ) (E : X → Y → Prop)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y) (htotal : (∑ x, a x) = ∑ y, b y) :
    (∃ q : X → Y → ℝ, IsFullPlan a b q ∧ ∀ x y, ¬ E x y → q x y = 0) ↔
      ∀ S : Finset X, (∑ x ∈ S, a x) ≤ ∑ y ∈ neighbors E S, b y := by
  classical
  constructor
  · rintro ⟨q, hq, hoff⟩ S
    have hsub : IsSubplan a b E q :=
      ⟨hq.nonneg, hoff, fun x => (hq.row_eq x).le, fun y => (hq.col_eq y).le⟩
    obtain ⟨p, hp, hmax, hub, _, _⟩ := deficient_cover a b E ha hb
    have hm : mass q = ∑ x, a x := by simp only [mass, hq.row_eq]
    have h1 := hmax q hsub
    have h2 := hub S
    linarith
  · intro hHall
    obtain ⟨q, hq, _, _, S, hS⟩ := deficient_strassen a b E ha hb htotal
    have hmass_le : mass (allowedPart E q) ≤ ∑ x, a x :=
      Finset.sum_le_sum fun x _ => (allowedPart_isSubplan (E := E) hq).row_le x
    have hmass_eq : mass (allowedPart E q) = ∑ x, a x := by linarith [hHall S]
    let p : X → Y → ℝ := allowedPart E q
    have hp : IsSubplan a b E p := allowedPart_isSubplan hq
    have hmrow : (∑ x, ∑ y, q x y) = ∑ x, a x := by simp only [hq.row_eq]
    have hsum : (∑ x, ∑ y, (q x y - p x y)) = 0 := by
      simp_rw [Finset.sum_sub_distrib]
      rw [hmrow, show (∑ x, ∑ y, p x y) = ∑ x, a x from hmass_eq, sub_self]
    have hpos (x : X) (y : Y) : 0 ≤ q x y - p x y := by
      by_cases h : E x y
      · simp [p, allowedPart, h]
      · simp [p, allowedPart, h, hq.nonneg]
    refine ⟨q, hq, ?_⟩
    intro x y h
    have hle : q x y - p x y ≤ ∑ i, ∑ j, (q i j - p i j) :=
      (Finset.single_le_sum (fun j _ => hpos x j) (Finset.mem_univ y)).trans
        (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hpos i j)
          (Finset.mem_univ x))
    rw [hsum, hp.off x y h, sub_zero] at hle
    exact le_antisymm hle (hq.nonneg x y)

end InvariantsUniversality.Transport.FiniteHall

#print axioms MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.max_flow_min_cut
#print axioms InvariantsUniversality.Transport.FiniteHall.exists_subplan_cover
#print axioms InvariantsUniversality.Transport.FiniteHall.exists_completion
#print axioms InvariantsUniversality.Transport.FiniteHall.deficient_strassen
#print axioms InvariantsUniversality.Transport.FiniteHall.exists_supported_fullPlan_iff

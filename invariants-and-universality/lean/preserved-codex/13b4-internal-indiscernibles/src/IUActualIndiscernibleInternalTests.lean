import IUActualIndiscernibleRelativeHulls

/-!
# Membership tests on the actual indiscernible term hulls

Partial formalization of Geometry-of-Measure-Extensions, §13.B.4, lines
3575–3628. The import is the checked external construction. The only ambient
set structure for the internal tests is the membership reduct on V κ.

* Inside.satisfaction interprets set-coded syntax and assignments via
  Tarski clauses in V κ. The proof compares arbitrary certificates with
  actual formula realization by induction.
* Inside.actual_stage and Inside.all_lengths use one bounded set of tests.
  The stage witnesses are constructed from the original terms, equality
  quotient, collapse and finite placements.
* Inside.marked_satisfaction recovers a whole rooted presentation and
  interprets the decoded set as the predicate on an arbitrary small domain.
* IUActualIndiscernibleInternalTests states the precise joint result.
  The source graph and well-order are dependencies. Uniqueness of the
  theory is relative to the actual witnesses. No sharp theorem is claimed.
-/

namespace IU.CardinalFoundation.Inside

open scoped Cardinal Ordinal

universe u
noncomputable section

abbrev V (κ : Cardinal.{u}) := ZFSet.vonNeumann κ.ord

variable {κ : Cardinal.{u}} {a : Ordinal.{u}} {x y X Y : ZFSet.{u}}

theorem range_mem (hκ : κ.IsInaccessible) {ι : Type u} (hι : #ι < κ)
    (f : ι → ZFSet.{u}) (hf : ∀ i, f i ∈ V κ) : ZFSet.range f ∈ V κ := by
  rw [ZFSet.mem_vonNeumann, ZFSet.rank_range]
  exact Ordinal.iSup_lt_of_lt_cof (hι.trans_le hκ.le_cof_ord)
    (fun i => (Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).succ_lt
      (ZFSet.mem_vonNeumann.mp (hf i)))

theorem ord_mem (h : a < κ.ord) : a.toZFSet ∈ V κ := by
  rwa [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]

theorem omega_mem (hκ : κ.IsInaccessible) : (ω : Ordinal.{u}).toZFSet ∈ V κ := by
  apply ord_mem
  rw [Cardinal.lt_ord, Ordinal.card_omega0]
  exact hκ.aleph0_lt

theorem nat_mem (hκ : κ.IsInaccessible) (n : ℕ) : (n : Ordinal.{u}).toZFSet ∈ V κ := by
  apply ord_mem
  rw [Cardinal.lt_ord, Ordinal.card_nat]
  exact hκ.nat_lt n

theorem pair_mem (hκ : κ.IsInaccessible) (hx : x ∈ V κ) (hy : y ∈ V κ) :
    ZFSet.pair x y ∈ V κ := by
  have hl := Cardinal.isSuccLimit_ord hκ.aleph0_lt.le
  have hs := hl.succ_lt (ZFSet.mem_vonNeumann.mp hx)
  have ht := hl.succ_lt (ZFSet.mem_vonNeumann.mp hy)
  rw [ZFSet.mem_vonNeumann, ZFSet.pair, ZFSet.rank_pair, ZFSet.rank_singleton, ZFSet.rank_pair]
  exact max_lt (hl.succ_lt hs) (hl.succ_lt (max_lt hs ht))

theorem power_mem (hκ : κ.IsInaccessible) (hx : x ∈ V κ) : ZFSet.powerset x ∈ V κ := by
  rw [ZFSet.mem_vonNeumann, ZFSet.rank_powerset]
  exact (Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).succ_lt (ZFSet.mem_vonNeumann.mp hx)

theorem prod_mem (hκ : κ.IsInaccessible) (hx : x ∈ V κ) (hy : y ∈ V κ) :
    ZFSet.prod x y ∈ V κ := by
  have hu : x ∪ y ∈ V κ := by
    rw [ZFSet.mem_vonNeumann, ZFSet.rank_union]
    exact max_lt (ZFSet.mem_vonNeumann.mp hx) (ZFSet.mem_vonNeumann.mp hy)
  unfold ZFSet.prod ZFSet.pairSep
  exact ZFSet.mem_vonNeumann_of_subset ZFSet.sep_subset (power_mem hκ (power_mem hκ hu))

theorem funs_mem (hκ : κ.IsInaccessible) (hx : x ∈ V κ) (hy : y ∈ V κ) :
    ZFSet.funs x y ∈ V κ :=
  ZFSet.mem_vonNeumann_of_subset ZFSet.sep_subset (power_mem hκ (prod_mem hκ hx hy))

section Graph
variable {ι : Type*} [Small.{u} ι] {d f : ι → ZFSet.{u}}

/-- A set of Kuratowski ordered pairs, with an explicit domain labeling. -/
def graph (d f : ι → ZFSet.{u}) := ZFSet.range fun i => ZFSet.pair (d i) (f i)

theorem mem_graph {z : ZFSet.{u}} : z ∈ graph d f ↔ ∃ i, ZFSet.pair (d i) (f i) = z :=
  ZFSet.mem_range

theorem pair_mem_graph : ZFSet.pair x y ∈ graph d f ↔ ∃ i, d i = x ∧ f i = y := by
  simp only [mem_graph, ZFSet.pair_inj]

theorem graph_read (hd : Function.Injective d) (f : ι → ZFSet.{u}) (i : ι) (z : ZFSet.{u}) :
    ZFSet.pair (d i) z ∈ graph d f ↔ f i = z := by
  constructor
  · intro h
    obtain ⟨j, he, rfl⟩ := pair_mem_graph.mp h
    exact congrArg f (hd he).symm
  · exact fun h => pair_mem_graph.mpr ⟨i, rfl, h⟩

theorem graph_isFunc (hd : Function.Injective d) (hf : ∀ i, f i ∈ Y) :
    ZFSet.IsFunc (ZFSet.range d) Y (graph d f) := by
  constructor
  · intro z hz
    obtain ⟨i, rfl⟩ := mem_graph.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_range_self i, hf i⟩
  · intro z hz
    obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hz
    refine ⟨f i, pair_mem_graph.mpr ⟨i, rfl, rfl⟩, ?_⟩
    intro w hw
    obtain ⟨j, he, rfl⟩ := pair_mem_graph.mp hw
    exact congrArg f (hd he)

theorem graph_mem_funs (hd : Function.Injective d) (hf : ∀ i, f i ∈ Y) :
    graph d f ∈ ZFSet.funs (ZFSet.range d) Y :=
  ZFSet.mem_funs.mpr (graph_isFunc hd hf)

end Graph

theorem graph_mem {ι : Type u} {d f : ι → ZFSet.{u}} (hκ : κ.IsInaccessible) (hι : #ι < κ)
    (hd : ∀ i, d i ∈ V κ) (hf : ∀ i, f i ∈ V κ) : graph d f ∈ V κ :=
  range_mem hκ hι _ fun i => pair_mem hκ (hd i) (hf i)

/-- The ordinal positions label exactly the elements of the von Neumann ordinal. -/
theorem ord_domain (a : Ordinal.{u}) :
    ZFSet.range (fun i : a.ToType => (i : Ordinal).toZFSet) = a.toZFSet := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_range, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.toOrd.property, rfl⟩
  · rintro ⟨δ, hδ, rfl⟩
    refine ⟨Ordinal.ToType.mk ⟨δ, hδ⟩, ?_⟩
    simp only [Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]

theorem ord_domain_injective (a : Ordinal.{u}) :
    Function.Injective (fun i : a.ToType => (i : Ordinal).toZFSet) :=
  fun _ _ h => (@Ordinal.ToType.mk a).symm.injective (Subtype.ext (Ordinal.toZFSet_injective h))

def ordGraph (f : a.ToType → ZFSet.{u}) :=
  graph (fun i : a.ToType => (i : Ordinal).toZFSet) f

theorem pair_mem_ordGraph (f : a.ToType → ZFSet.{u}) (i : a.ToType) (y : ZFSet.{u}) :
    ZFSet.pair (i : Ordinal).toZFSet y ∈ ordGraph f ↔ f i = y :=
  graph_read (ord_domain_injective a) f i y

variable {g : a.ToType → ZFSet.{u}}

theorem ordGraph_isFunc (hg : ∀ i, g i ∈ X) : ZFSet.IsFunc a.toZFSet X (ordGraph g) := by
  rw [← ord_domain a]
  exact graph_isFunc (ord_domain_injective a) hg

theorem ordGraph_mem_funs (hg : ∀ i, g i ∈ X) : ordGraph g ∈ ZFSet.funs a.toZFSet X :=
  ZFSet.mem_funs.mpr (ordGraph_isFunc hg)

theorem ordGraph_mem (hκ : κ.IsInaccessible) (ha : a < κ.ord) (hX : X ∈ V κ)
    (hg : ∀ i, g i ∈ X) : ordGraph g ∈ V κ :=
  (ZFSet.isTransitive_vonNeumann _).mem_trans (ordGraph_mem_funs hg)
    (funs_mem hκ (ord_mem ha) hX)

theorem assignment (hκ : κ.IsInaccessible) (ha : a < κ.ord) (hX : X ∈ V κ)
    (p : a.ToType → ↥X) :
    ∃ G ∈ V κ, G ∈ ZFSet.funs a.toZFSet X ∧
      ∀ i : a.ToType, ∀ y, ZFSet.pair (i : Ordinal).toZFSet y ∈ G ↔ (p i).val = y :=
  ⟨ordGraph (fun i => (p i).val), ordGraph_mem hκ ha hX (fun i => (p i).property),
    ordGraph_mem_funs (fun i => (p i).property), pair_mem_ordGraph _⟩

private theorem reindex_assignment {J : Type} (hκ : κ.IsInaccessible)
    (ha : a.toZFSet ∈ V κ) (hX : X ∈ V κ) (p : J → ↥X) (c : J → Ordinal.{u})
    (hc : Function.Injective c) (hdom : ∀ o, o < a ↔ ∃ i, c i = o) :
    ∃ G ∈ V κ, G ∈ ZFSet.funs a.toZFSet X ∧
      ∀ i : J, ∀ y, ZFSet.pair (c i).toZFSet y ∈ G ↔ (p i).val = y := by
  let d (i : J) := (c i).toZFSet
  have hd : Function.Injective d := Ordinal.toZFSet_injective.comp hc
  have hr : ZFSet.range d = a.toZFSet := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_range, Ordinal.mem_toZFSet_iff]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨c i, (hdom _).mpr ⟨i, rfl⟩, rfl⟩
    · rintro ⟨o, ho, rfl⟩
      obtain ⟨i, rfl⟩ := (hdom _).mp ho
      exact ⟨i, rfl⟩
  have hf := graph_mem_funs hd (f := fun i => (p i).val) (fun i => (p i).property)
  rw [hr] at hf
  exact ⟨_, (ZFSet.isTransitive_vonNeumann _).mem_trans hf (funs_mem hκ ha hX),
    hf, graph_read hd _⟩

theorem omega_assignment (hκ : κ.IsInaccessible) (hX : X ∈ V κ) (p : ℕ → ↥X) :
    ∃ G ∈ V κ, G ∈ ZFSet.funs (ω : Ordinal.{u}).toZFSet X ∧
      ∀ i : ℕ, ∀ y, ZFSet.pair (i : Ordinal).toZFSet y ∈ G ↔ (p i).val = y :=
  reindex_assignment hκ (omega_mem hκ) hX p (fun i => i) Nat.cast_injective
    (fun _ => Ordinal.lt_omega0.trans (exists_congr fun _ => eq_comm))

theorem fin_assignment (hκ : κ.IsInaccessible) (hX : X ∈ V κ) {n : ℕ} (p : Fin n → ↥X) :
    ∃ G ∈ V κ, G ∈ ZFSet.funs (n : Ordinal.{u}).toZFSet X ∧
      ∀ i : Fin n, ∀ y, ZFSet.pair (i.val : Ordinal).toZFSet y ∈ G ↔ (p i).val = y := by
  refine reindex_assignment hκ (nat_mem hκ n) hX p (fun i => i.val)
    (fun _ _ h => Fin.ext (Nat.cast_injective h)) ?_
  intro o
  constructor
  · intro ho
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (ho.trans (Ordinal.natCast_lt_omega0 n))
    exact ⟨⟨k, Nat.cast_lt.mp ho⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact Nat.cast_lt.mpr i.isLt

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open Relative FirstOrder FirstOrder.Language
open scoped Ordinal

universe u
noncomputable section

abbrev numeral (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet

def freeKey (i : ℕ) : ZFSet.{u} := ZFSet.pair (numeral 0) (numeral i)
def boundKey (i : ℕ) : ZFSet.{u} := ZFSet.pair (numeral 1) (numeral i)

variable {m k : ℕ}

def slot : Fin m ⊕ Fin k → ZFSet.{u}
  | .inl i => freeKey i.val
  | .inr i => boundKey i.val

theorem numeral_injective : Function.Injective numeral.{u} :=
  Ordinal.toZFSet_injective.comp Nat.cast_injective

theorem numeral_mem_omega (n : ℕ) : numeral n ∈ (ω : Ordinal.{u}).toZFSet :=
  Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)

theorem slot_injective : Function.Injective (@slot.{u} m k) := by
  intro i j
  cases i <;> cases j <;>
    simp [slot, freeKey, boundKey, ZFSet.pair_inj, numeral_injective.eq_iff]
  all_goals exact Fin.ext

theorem slot_mem (i : Fin m ⊕ Fin k) :
    slot i ∈ ZFSet.prod (ω : Ordinal.{u}).toZFSet (ω : Ordinal.{u}).toZFSet := by
  cases i <;> exact ZFSet.pair_mem_prod.mpr ⟨numeral_mem_omega _, numeral_mem_omega _⟩

variable {D : ZFSet.{u}} (v : Fin m → ↥D) (w : Fin k → ↥D)

/-- The two kinds of variable have disjoint keys in a single set graph. -/
def env := graph slot (fun i => (Sum.elim v w i).val)

theorem env_sub : env v w ⊆ ZFSet.prod
    (ZFSet.prod (ω : Ordinal.{u}).toZFSet (ω : Ordinal.{u}).toZFSet) D := by
  intro z hz
  obtain ⟨i, rfl⟩ := mem_graph.mp hz
  exact ZFSet.pair_mem_prod.mpr ⟨slot_mem i, (Sum.elim v w i).property⟩

theorem env_read (i : Fin m ⊕ Fin k) (z : ZFSet.{u}) :
    ZFSet.pair (slot i) z ∈ env v w ↔ (Sum.elim v w i).val = z :=
  graph_read slot_injective (fun j => (Sum.elim v w j).val) i z

/-- A new bound variable appends exactly one ordered pair to the graph. -/
theorem env_snoc (x : D) :
    env v (Fin.snoc w x) = insert (ZFSet.pair (boundKey k) x.val) (env v w) := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_insert_iff]
  constructor
  · intro hz
    obtain ⟨i, rfl⟩ := mem_graph.mp hz
    cases i with
    | inl j => exact Or.inr (mem_graph.mpr ⟨.inl j, rfl⟩)
    | inr i =>
      cases i using Fin.lastCases with
      | last =>
        left
        simp only [slot, Fin.val_last, Sum.elim_inr, Fin.snoc_last]
      | cast j =>
        right
        refine mem_graph.mpr ⟨.inr j, ?_⟩
        simp only [slot, Fin.val_castSucc, Sum.elim_inr, Fin.snoc_castSucc]
  · rintro (rfl | hz)
    · refine mem_graph.mpr ⟨.inr (Fin.last k), ?_⟩
      simp only [slot, Fin.val_last, Sum.elim_inr, Fin.snoc_last]
    · obtain ⟨i, rfl⟩ := mem_graph.mp hz
      cases i with
      | inl j => exact mem_graph.mpr ⟨.inl j, rfl⟩
      | inr j =>
        refine mem_graph.mpr ⟨.inr j.castSucc, ?_⟩
        simp only [slot, Fin.val_castSucc, Sum.elim_inr, Fin.snoc_castSucc]

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open Relative FirstOrder FirstOrder.Language
open scoped Ordinal

universe u
noncomputable section

variable {m k : ℕ}

def node (t x y : ZFSet.{u}) := ZFSet.pair t (ZFSet.pair x y)

def operand : language.Term (Fin m ⊕ Fin k) → ZFSet.{u}
  | .var i => slot i
  | .func r _ => nomatch r

def syntaxCode : ∀ {k}, language.BoundedFormula (Fin m) k → ZFSet.{u}
  | _, .falsum => node (numeral 0) (numeral 0) (numeral 0)
  | _, .equal t s => node (numeral 1) (operand t) (operand s)
  | _, .rel Rel.mem t => node (numeral 2) (operand (t 0)) (operand (t 1))
  | _, .rel Rel.pred t => node (numeral 3) (operand (t 0)) (operand (t 0))
  | _, .imp φ ψ => node (numeral 4) (syntaxCode φ) (syntaxCode ψ)
  | k, .all φ => node (numeral 5) (boundKey k) (syntaxCode φ)

theorem num_eq {a b : ℕ} : numeral.{u} a = numeral b ↔ a = b :=
  numeral_injective.eq_iff

theorem node_eq {t x y r u v : ZFSet.{u}} : node t x y = node r u v ↔ t = r ∧ x = u ∧ y = v := by
  simp only [node, ZFSet.pair_inj]

theorem operand_injective : Function.Injective (operand.{u} (m := m) (k := k)) := by
  intro t r
  cases t with
  | func F _ => exact Empty.elim F
  | var i =>
    cases r with
    | func F _ => exact Empty.elim F
    | var j => exact fun h => congrArg Term.var (slot_injective h)

theorem syntaxCode_injective :
    Function.Injective (syntaxCode.{u} (m := m) (k := k)) := by
  intro φ ψ h
  induction φ <;> cases ψ
  all_goals try casesm* language.Relations _
  all_goals simp [syntaxCode, node_eq, num_eq, operand_injective.eq_iff] at h

  case falsum.falsum => rfl
  case equal.equal => exact congrArg₂ BoundedFormula.equal h.1 h.2
  case rel.rel.mem.mem =>
    apply congrArg (BoundedFormula.rel (L := language) (l := 2) Rel.mem)
    apply funext
    exact Fin.forall_fin_two.mpr h
  case rel.rel.pred.pred =>
    apply congrArg (BoundedFormula.rel (L := language) (l := 1) Rel.pred)
    funext i
    rw [Fin.eq_zero i]
    exact h
  case imp.imp =>
    rename_i ih₁ ih₂ _ _
    exact congrArg₂ BoundedFormula.imp (ih₁ h.1) (ih₂ h.2)
  case all.all =>
    rename_i ih _
    exact congrArg BoundedFormula.all (ih h)

private theorem num_mem_omega (n : ℕ) : numeral.{u} n ∈ ZFSet.vonNeumann ω := by
  rw [ZFSet.mem_vonNeumann, numeral, Ordinal.rank_toZFSet]
  exact Ordinal.natCast_lt_omega0 n

private theorem pair_mem_omega {x y : ZFSet.{u}} (hx : x ∈ ZFSet.vonNeumann ω)
    (hy : y ∈ ZFSet.vonNeumann ω) : ZFSet.pair x y ∈ ZFSet.vonNeumann ω := by
  have hl := Ordinal.isSuccLimit_omega0.{u}
  have hs := hl.succ_lt (ZFSet.mem_vonNeumann.mp hx)
  have ht := hl.succ_lt (ZFSet.mem_vonNeumann.mp hy)
  rw [ZFSet.mem_vonNeumann, ZFSet.pair, ZFSet.rank_pair, ZFSet.rank_singleton, ZFSet.rank_pair]
  exact max_lt (hl.succ_lt hs) (hl.succ_lt (max_lt hs ht))

private theorem node_mem_omega (n : ℕ) {x y : ZFSet.{u}} (hx : x ∈ ZFSet.vonNeumann ω)
    (hy : y ∈ ZFSet.vonNeumann ω) : node (numeral n) x y ∈ ZFSet.vonNeumann ω :=
  pair_mem_omega (num_mem_omega n) (pair_mem_omega hx hy)

private theorem operand_mem_omega (t : language.Term (Fin m ⊕ Fin k)) :
    operand.{u} t ∈ ZFSet.vonNeumann ω := by
  cases t with
  | func F _ => exact Empty.elim F
  | var i => cases i <;> exact pair_mem_omega (num_mem_omega _) (num_mem_omega _)

theorem syntaxCode_mem (φ : language.BoundedFormula (Fin m) k) :
    syntaxCode.{u} φ ∈ ZFSet.vonNeumann ω := by
  induction φ with
  | falsum => exact node_mem_omega 0 (num_mem_omega 0) (num_mem_omega 0)
  | equal t s => exact node_mem_omega 1 (operand_mem_omega t) (operand_mem_omega s)
  | rel R t =>
    cases R with
    | mem => exact node_mem_omega 2 (operand_mem_omega (t 0)) (operand_mem_omega (t 1))
    | pred => exact node_mem_omega 3 (operand_mem_omega (t 0)) (operand_mem_omega (t 0))
  | imp _ _ ih₁ ih₂ => exact node_mem_omega 4 ih₁ ih₂
  | all _ ih => exact node_mem_omega 5 (pair_mem_omega (num_mem_omega 1) (num_mem_omega _)) ih

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {κ : Cardinal.{u}} {W A D R T : ZFSet.{u}} {m k : ℕ}

/-- A row carries both arities, its syntax tree and the assignment graph. -/
def key (m k c e : ZFSet.{u}) := ZFSet.pair (ZFSet.pair m k) (ZFSet.pair c e)

def row (φ : language.BoundedFormula (Fin m) k) (v : Fin m → ↥D) (w : Fin k → ↥D) :=
  key (numeral m) (numeral k) (syntaxCode φ) (env v w)

def rowsBound (D : ZFSet.{u}) :=
  let square := ZFSet.prod (ω : Ordinal.{u}).toZFSet (ω : Ordinal.{u}).toZFSet
  ZFSet.prod square (ZFSet.prod (ZFSet.vonNeumann ω) (ZFSet.powerset (ZFSet.prod square D)))

theorem rowsBound_mem (hκ : κ.IsInaccessible) (hD : D ∈ V κ) : rowsBound D ∈ V κ := by
  have sq := prod_mem hκ (omega_mem hκ) (omega_mem hκ)
  have lt : (ω : Ordinal.{u}) < κ.ord := by
    rw [Cardinal.lt_ord, Ordinal.card_omega0]
    exact hκ.aleph0_lt
  exact prod_mem hκ sq (prod_mem hκ (ZFSet.vonNeumann_mem_of_lt lt)
    (power_mem hκ (prod_mem hκ sq hD)))

variable (φ : language.BoundedFormula (Fin m) k) (v : Fin m → ↥D) (w : Fin k → ↥D)

theorem row_bound : row φ v w ∈ rowsBound D :=
  ZFSet.pair_mem_prod.mpr
    ⟨ZFSet.pair_mem_prod.mpr ⟨numeral_mem_omega _, numeral_mem_omega _⟩,
    ZFSet.pair_mem_prod.mpr ⟨syntaxCode_mem φ, ZFSet.mem_powerset.mpr (env_sub v w)⟩⟩

theorem row_mem (hκ : κ.IsInaccessible) (hD : D ∈ V κ) : row φ v w ∈ V κ :=
  (ZFSet.isTransitive_vonNeumann _).mem_trans (row_bound φ v w) (rowsBound_mem hκ hD)

def Rows (D : ZFSet.{u}) := ZFSet.sep (fun z =>
    ∃ (m k : ℕ) (φ : language.BoundedFormula (Fin m) k) (v : Fin m → ↥D) (w : Fin k → ↥D),
      z = row φ v w) (rowsBound D)

def TrueRows (A D : ZFSet.{u}) := ZFSet.sep (fun z =>
    ∃ (m k : ℕ) (φ : language.BoundedFormula (Fin m) k) (v : Fin m → ↥D) (w : Fin k → ↥D),
      z = row φ v w ∧ @BoundedFormula.Realize language _ (structureOn A D) _ _ φ v w)
    (Rows D)

theorem row_valid : row φ v w ∈ Rows D :=
  ZFSet.mem_sep.mpr ⟨row_bound φ v w, m, k, φ, v, w, rfl⟩

theorem env_eq {v' : Fin m → ↥D} {w' : Fin k → ↥D} (h : env v w = env v' w') :
    v = v' ∧ w = w' := by
  have eq (i : Fin m ⊕ Fin k) : (Sum.elim v w i).val = (Sum.elim v' w' i).val := by
    rw [← env_read, h, env_read]
  exact ⟨funext fun i => Subtype.ext (eq (.inl i)), funext fun i => Subtype.ext (eq (.inr i))⟩

theorem row_true (A : ZFSet.{u}) : row φ v w ∈ TrueRows A D ↔
    @BoundedFormula.Realize language _ (structureOn A D) _ _ φ v w := by
  constructor
  · intro h
    obtain ⟨_, n, l, ψ, v', w', he, ht⟩ := ZFSet.mem_sep.mp h
    simp only [row, key, ZFSet.pair_inj, num_eq] at he
    obtain ⟨⟨rfl, rfl⟩, he, he'⟩ := he
    obtain rfl := syntaxCode_injective he
    obtain ⟨rfl, rfl⟩ := env_eq v w he'
    exact ht
  · exact fun h => ZFSet.mem_sep.mpr ⟨row_valid φ v w, m, k, φ, v, w, rfl, h⟩

theorem rows_mem (hκ : κ.IsInaccessible) (hD : D ∈ V κ) : Rows D ∈ V κ :=
  ZFSet.mem_vonNeumann_of_subset ZFSet.sep_subset (rowsBound_mem hκ hD)

theorem trueRows_mem (hκ : κ.IsInaccessible) (hD : D ∈ V κ) : TrueRows A D ∈ V κ :=
  ZFSet.mem_vonNeumann_of_subset ZFSet.sep_subset (rows_mem hκ hD)

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {κ : Cardinal.{u}} {W A D R T : ZFSet.{u}} {m k : ℕ}

def tags (i : Fin 6) := numeral.{u} i.val

/-- The six local clauses for a proposed domain R and truth set T.
The quantifier clause requires a row for every allowed extension. -/
def clause (W D A R T : ZFSet.{u}) (t : Fin 6 → ZFSet.{u})
    (m k b x y e : ZFSet.{u}) : Prop :=
  let z := key m k (node b x y) e
  let left := key m k x e
  let right := key m k y e
  let child (w : W) := key m (insert k k) y (insert (ZFSet.pair x w.val) e)
  (b = t 0 ∧ z ∉ T) ∨
  (b = t 1 ∧ (z ∈ T ↔ ∃ w : W, ZFSet.pair x w.val ∈ e ∧ ZFSet.pair y w.val ∈ e)) ∨
  (b = t 2 ∧ (z ∈ T ↔ ∃ w v : W, ZFSet.pair x w.val ∈ e ∧ ZFSet.pair y v.val ∈ e ∧
      w.val ∈ v.val)) ∨
  (b = t 3 ∧ (z ∈ T ↔ ∃ w : W, ZFSet.pair x w.val ∈ e ∧ w.val ∈ A)) ∨
  (b = t 4 ∧ left ∈ R ∧ right ∈ R ∧ (z ∈ T ↔ (left ∈ T → right ∈ T))) ∨
  (b = t 5 ∧ (∀ w : W, w.val ∈ D → child w ∈ R) ∧
    (z ∈ T ↔ ∀ w : W, w.val ∈ D → child w ∈ T))

def Rules (W D A R T : ZFSet.{u}) (t : Fin 6 → ZFSet.{u}) : Prop :=
  ∀ m k b x y e : W, key m.val k.val (node b.val x.val y.val) e.val ∈ R →
    clause W D A R T t m.val k.val b.val x.val y.val e.val

def ValidAt (W D A z : ZFSet.{u}) (t : Fin 6 → ZFSet.{u}) : Prop :=
  ∃ R T : W, Rules W D A R.val T.val t ∧ z ∈ R.val ∧ z ∈ T.val

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {κ : Cardinal.{u}} {W A D R T : ZFSet.{u}} {m k : ℕ}

private theorem pair_parts (ht : W.IsTransitive) {x y : ZFSet.{u}} (h : ZFSet.pair x y ∈ W) :
    x ∈ W ∧ y ∈ W := by
  have he : ({x, y} : ZFSet.{u}) ∈ W :=
    ht.mem_trans (ZFSet.mem_pair.mpr (Or.inr rfl)) h
  exact ⟨ht.mem_trans (ZFSet.mem_pair.mpr (Or.inl rfl)) he,
    ht.mem_trans (ZFSet.mem_pair.mpr (Or.inr rfl)) he⟩

private theorem operand_read {D : ZFSet.{u}} [language.Structure ↥D]
    (v : Fin m → ↥D) (w : Fin k → ↥D) (t : language.Term (Fin m ⊕ Fin k)) (z : ZFSet.{u}) :
    ZFSet.pair (operand t) z ∈ env v w ↔ (t.realize (Sum.elim v w)).val = z := by
  cases t with
  | var i => exact env_read v w i z
  | func r _ => exact Empty.elim r

private theorem snoc_row (φ : language.BoundedFormula (Fin m) (k+1)) (v : Fin m → ↥D)
    (w : Fin k → ↥D) (x : D) :
    key (numeral m) (insert (numeral k) (numeral k)) (syntaxCode φ)
      (insert (ZFSet.pair (boundKey k) x.val) (env v w)) = row φ v (Fin.snoc w x) := by
  have he : numeral.{u} (k+1) = insert (numeral k) (numeral k) := by
    unfold numeral
    rw [Nat.cast_succ, Ordinal.toZFSet_add_one]
  rw [row, env_snoc, he]

private def localLaw (D A R T : ZFSet.{u}) (v : Fin m → ↥D) :
    ∀ {k}, language.BoundedFormula (Fin m) k → (Fin k → ↥D) → Prop
  | _, .falsum, w => row .falsum v w ∉ T
  | _, .equal t s, w =>
    row (.equal t s) v w ∈ T ↔
      @BoundedFormula.Realize language _ (structureOn A D) _ _ (.equal t s) v w
  | _, .rel r t, w =>
    row (.rel r t) v w ∈ T ↔
      @BoundedFormula.Realize language _ (structureOn A D) _ _ (.rel r t) v w
  | _, .imp φ ψ, w => row φ v w ∈ R ∧ row ψ v w ∈ R ∧
    (row (.imp φ ψ) v w ∈ T ↔ (row φ v w ∈ T → row ψ v w ∈ T))
  | _, .all φ, w => (∀ x : D, row φ v (Fin.snoc w x) ∈ R) ∧
    (row (.all φ) v w ∈ T ↔ ∀ x : D, row φ v (Fin.snoc w x) ∈ T)

private theorem clause_all (ht : W.IsTransitive) (hd : D ∈ W)
    (φ : language.BoundedFormula (Fin m) (k+1)) (v : Fin m → ↥D)
    (w : Fin k → ↥D) (S : ZFSet.{u}) :
    (∀ x : W, x.val ∈ D →
      key (numeral m) (insert (numeral k) (numeral k)) (syntaxCode φ)
        (insert (ZFSet.pair (boundKey k) x.val) (env v w)) ∈ S) ↔
    ∀ x : D, row φ v (Fin.snoc w x) ∈ S := by
  constructor
  · intro h x
    rw [← snoc_row]
    exact h ⟨x.val, ht.mem_trans x.property hd⟩ x.property
  · intro h x hx
    exact (snoc_row φ v w ⟨x.val, hx⟩).symm ▸ h ⟨x.val, hx⟩

private theorem clause_iff (ht : W.IsTransitive) (hd : D ∈ W)
    (A R T : ZFSet.{u}) (v : Fin m → ↥D) (w : Fin k → ↥D)
    (φ : language.BoundedFormula (Fin m) k) {b x y : ZFSet.{u}}
    (he : syntaxCode φ = node b x y) :
    clause W D A R T tags (numeral m) (numeral k) b x y (env v w) ↔
    localLaw D A R T v φ w := by
  let := structureOn A D
  cases φ
  case' rel n r t => cases r
  all_goals
    rw [syntaxCode, node_eq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    simp only [clause, tags, num_eq, localLaw]
    have hmem (z : D) : z.val ∈ W := ht.mem_trans z.property hd
    simp [operand_read, row, syntaxCode, hmem, -Subtype.forall]
  case rel.mem => rfl
  case rel.pred => rfl
  case equal => exact iff_congr Iff.rfl eq_comm
  case all =>
    rw [clause_all ht hd, clause_all ht hd]
    rfl

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {κ : Cardinal.{u}} {W A D R T : ZFSet.{u}} {m k : ℕ}

/-- The bounded table and its subtable of true rows supply the witnesses. -/
theorem canonical_rules (ht : W.IsTransitive) (hd : D ∈ W) (A : ZFSet.{u}) :
    Rules W D A (Rows D) (TrueRows A D) tags := by
  intro u j b x y e hz
  obtain ⟨_, m, k, φ, v, w, he⟩ := ZFSet.mem_sep.mp hz
  simp only [row, key, ZFSet.pair_inj] at he
  obtain ⟨⟨hu,hj⟩,hc,he⟩ := he
  rw [hu, hj, he, clause_iff ht hd _ _ _ v w φ hc.symm]
  let := structureOn A D
  cases φ with
  | falsum => exact fun h => (row_true _ v w A).mp h
  | equal t s => exact row_true _ v w A
  | rel r t => exact row_true _ v w A
  | imp φ ψ =>
    rw [localLaw, row_true, row_true, row_true]
    exact ⟨row_valid _ _ _, row_valid _ _ _, Iff.rfl⟩
  | all φ =>
    rw [localLaw, row_true, BoundedFormula.realize_all]
    exact ⟨fun _ => row_valid _ _ _, forall_congr' fun x => (row_true _ v _ A).symm⟩

private theorem read_clause (ht : W.IsTransitive) (hd : D ∈ W) (hr : R ∈ W)
    (h : Rules W D A R T tags) (φ : language.BoundedFormula (Fin m) k)
    (v : Fin m → ↥D) (w : Fin k → ↥D) (hz : row φ v w ∈ R) :
    localLaw D A R T v φ w := by
  have shape : ∃ b x y, syntaxCode.{u} φ = node b x y := by
    cases φ
    case' rel n r t => cases r
    all_goals exact ⟨_, _, _, rfl⟩
  obtain ⟨b, x, y, hb⟩ := shape
  rw [row, hb] at hz
  obtain ⟨h1, h2⟩ := pair_parts ht (ht.mem_trans hz hr)
  obtain ⟨hm,hk⟩ := pair_parts ht h1
  obtain ⟨hc,he⟩ := pair_parts ht h2
  obtain ⟨htg,hxy⟩ := pair_parts ht hc
  obtain ⟨hx,hy⟩ := pair_parts ht hxy
  exact (clause_iff ht hd A R T v w φ hb).mp
    (h ⟨_,hm⟩ ⟨_,hk⟩ ⟨_,htg⟩ ⟨_,hx⟩ ⟨_,hy⟩ ⟨_,he⟩ hz)

/-- Structural induction on stock bounded formulas. Every certificate
which contains the requested row must evaluate it correctly. -/
theorem rules_agree (ht : W.IsTransitive) (hd : D ∈ W) (hr : R ∈ W)
    (h : Rules W D A R T tags) (φ : language.BoundedFormula (Fin m) k)
    (v : Fin m → ↥D) (w : Fin k → ↥D) (hz : row φ v w ∈ R) :
    row φ v w ∈ T ↔ @BoundedFormula.Realize language _ (structureOn A D) _ _ φ v w := by
  let := structureOn A D
  induction φ with
  | falsum =>
    exact iff_false_intro (read_clause ht hd hr h _ v w hz)
  | equal t s => exact read_clause ht hd hr h _ v w hz
  | rel r t => exact read_clause ht hd hr h _ v w hz
  | imp φ ψ ih jh =>
    obtain ⟨hf,hg,he⟩ := read_clause ht hd hr h _ v w hz
    exact he.trans (imp_congr (ih w hf) (jh w hg))
  | all φ ih =>
    obtain ⟨hc,he⟩ := read_clause ht hd hr h _ v w hz
    exact he.trans (forall_congr' fun x => ih (Fin.snoc w x) (hc x))

theorem validAt_iff (hκ : κ.IsInaccessible) (hd : D ∈ V κ) (A : ZFSet.{u})
    (φ : language.BoundedFormula (Fin m) k) (v : Fin m → ↥D) (w : Fin k → ↥D) :
    ValidAt (V κ) D A (row φ v w) tags ↔
      @BoundedFormula.Realize language _ (structureOn A D) _ _ φ v w := by
  have ht := ZFSet.isTransitive_vonNeumann κ.ord
  constructor
  · rintro ⟨R,T,h,hz,he⟩
    exact (rules_agree ht hd R.property h _ _ _ hz).mp he
  · intro h
    exact ⟨⟨_,rows_mem hκ hd⟩, ⟨_,trueRows_mem hκ hd⟩, canonical_rules ht hd A,
      row_valid φ v w, (row_true φ v w A).mpr h⟩

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative
universe u
noncomputable section

/-- A doubleton test, including the singleton case. -/
private def two {α : Type} (p x y : α) : language.Formula α :=
  let z : language.Term (α ⊕ Fin 1) := .var (.inr 0)
  ((Relations.formula₂ (L := language) Rel.mem z (.var (.inl p))).iff
    (z.equal (.var (.inl x)) ⊔ z.equal (.var (.inl y)))).iAlls (Fin 1)

private theorem realize_two (W : ZFSet.{u}) (ht : W.IsTransitive) {α : Type}
    (p x y : α) (v : α → ↥W) :
    @Formula.Realize language _ (structureOn ∅ W) _ (two p x y) v ↔
      (v p).val = ({(v x).val, (v y).val} : ZFSet.{u}) := by
  simp only [two, Formula.realize_iAlls, Formula.realize_iff, Formula.realize_sup,
    Formula.realize_equal, Formula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Subtype.ext_iff]
  change (∀ w : Fin 1 → ↥W, (w 0).val ∈ (v p).val ↔
    (w 0).val = (v x).val ∨ (w 0).val = (v y).val) ↔ _
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_pair]
    constructor
    · intro hz
      exact (h fun _ => ⟨z, ht.mem_trans hz (v p).property⟩).mp hz
    · rintro (rfl | rfl)
      · exact (h fun _ => v x).mpr (Or.inl rfl)
      · exact (h fun _ => v y).mpr (Or.inr rfl)
  · intro h w
    rw [h, ZFSet.mem_pair]

/-- In order, the witnesses are {x}, {x,y}, and the Kuratowski pair (x,y).
The free variables are R, x, y. -/
def edge : language.Formula (Fin 3) :=
  let m : language.Formula (Fin 3 ⊕ Fin 3) :=
    Relations.formula₂ (L := language) Rel.mem (.var (.inr 2)) (.var (.inl 0))
  (m ⊓ (two (.inr 0) (.inl 1) (.inl 1) ⊓
    (two (.inr 1) (.inl 1) (.inl 2) ⊓ two (.inr 2) (.inr 0) (.inr 1)))).iExs (Fin 3)

theorem realize_edge (W : ZFSet.{u}) (ht : W.IsTransitive) (R x y : W) :
    @Formula.Realize language _ (structureOn ∅ W) _ edge ![R, x, y] ↔
      ZFSet.pair x.val y.val ∈ R.val := by
  simp only [edge, Formula.realize_iExs, Formula.realize_inf, Formula.realize_rel₂,
    Term.realize_var, realize_two W ht, Sum.elim_inl, Sum.elim_inr, ZFSet.pair_eq_singleton]
  change (∃ w : Fin 3 → ↥W, (w 2).val ∈ R.val ∧ (w 0).val = {x.val} ∧
    (w 1).val = {x.val, y.val} ∧ (w 2).val = {(w 0).val, (w 1).val}) ↔ _
  constructor
  · rintro ⟨w, h, h₀, h₁, h₂⟩
    rwa [h₂, h₀, h₁] at h
  · intro h
    have hp := ht.mem_trans h R.property
    have h₀ : ({x.val} : ZFSet.{u}) ∈ W :=
      ht.mem_trans (ZFSet.mem_pair.mpr (Or.inl rfl)) hp
    have h₁ : ({x.val, y.val} : ZFSet.{u}) ∈ W :=
      ht.mem_trans (ZFSet.mem_pair.mpr (Or.inr rfl)) hp
    exact ⟨![⟨_, h₀⟩, ⟨_, h₁⟩, ⟨_, hp⟩], h, rfl, rfl, rfl⟩

/-- At depth three the bound variables are the subset, the proposed minimum,
and a possible predecessor. -/
private def incoming : language.BoundedFormula (Fin 2) 3 :=
  BoundedFormula.relabel ![.inl 1, .inr 2, .inr 1] edge

private theorem realize_incoming (W : ZFSet.{u}) (ht : W.IsTransitive)
    (v : Fin 2 → ↥W) (w : Fin 3 → ↥W) :
    @BoundedFormula.Realize language _ (structureOn ∅ W) _ _ incoming v w ↔
      ZFSet.pair (w 2).val (w 1).val ∈ (v 1).val := by
  let := structureOn ∅ W
  rw [incoming, BoundedFormula.realize_relabel, Formula.boundedFormula_realize_eq_realize]
  have eq : Sum.elim v (w ∘ Fin.castAdd 0) ∘ ![.inl 1, .inr 2, .inr 1] =
      ![v 1, w 2, w 1] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k => rw [Fin.eq_zero k]; rfl
  rw [eq]
  exact realize_edge W ht _ _ _

/-- Every nonempty subset of D has an R-minimal member. The free variables are D, R. -/
def wfFormula : language.Formula (Fin 2) :=
  let m {n : ℕ} (x y : Fin 2 ⊕ Fin n) : language.BoundedFormula (Fin 2) n :=
    Relations.boundedFormula₂ (L := language) Rel.mem (.var x) (.var y)
  let sub : language.BoundedFormula (Fin 2) 1 :=
    .all ((m (.inr 1) (.inr 0)).imp (m (.inr 1) (.inl 0)))
  let ne : language.BoundedFormula (Fin 2) 1 := .ex (m (.inr 1) (.inr 0))
  let minimal : language.BoundedFormula (Fin 2) 2 :=
    m (.inr 1) (.inr 0) ⊓ .all ((m (.inr 2) (.inr 0)).imp incoming.not)
  .all (sub.imp (ne.imp minimal.ex))

private theorem realize_minimum (W : ZFSet.{u}) (ht : W.IsTransitive) (D R : W) :
    @Formula.Realize language _ (structureOn ∅ W) _ wfFormula ![D, R] ↔
      ∀ Y : W, (∀ z : W, z.val ∈ Y.val → z.val ∈ D.val) →
        (∃ z : W, z.val ∈ Y.val) → ∃ y : W, y.val ∈ Y.val ∧
          ∀ x : W, x.val ∈ Y.val → ZFSet.pair x.val y.val ∉ R.val := by
  simp only [wfFormula, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_rel₂, realize_incoming W ht]
  rfl

/-- Separation makes any external subset of the member subtype a ZFSet.
The subset hypothesis puts that very set in the range of the quantifier. -/
theorem realize_wf (W : ZFSet.{u}) (ht : W.IsTransitive) (D R : W)
    (sub : ∀ Y ⊆ D.val, Y ∈ W) :
    @Formula.Realize language _ (structureOn ∅ W) _ wfFormula ![D, R] ↔
      WellFounded (fun x y : ↥D.val => ZFSet.pair x.val y.val ∈ R.val) := by
  rw [realize_minimum W ht, WellFounded.wellFounded_iff_has_min]
  constructor
  · intro h S hS
    let Y := ZFSet.sep (fun z => ∃ x ∈ S, x.val = z) D.val
    have hY : Y ⊆ D.val := ZFSet.sep_subset
    have hW : Y ∈ W := sub Y hY
    have mem (x : D.val) (hx : x ∈ S) : x.val ∈ Y :=
      ZFSet.mem_sep.mpr ⟨x.property, x, hx, rfl⟩
    obtain ⟨z, hz⟩ := hS
    obtain ⟨w, hw, hmin⟩ := h ⟨Y, hW⟩ (fun _ hx => hY hx)
      ⟨⟨z.val, ht.mem_trans z.property D.property⟩, mem z hz⟩
    change w.val ∈ Y at hw
    unfold Y at hw
    obtain ⟨y, hy, ey⟩ := (ZFSet.mem_sep.mp hw).2
    refine ⟨y, hy, fun x hx => ?_⟩
    rw [ey]
    exact hmin ⟨x.val, ht.mem_trans x.property D.property⟩ (mem x hx)
  · intro h Y hY hne
    let S : Set ↥D.val := {x | x.val ∈ Y.val}
    obtain ⟨z, hz⟩ := hne
    obtain ⟨y, hy, hmin⟩ := h S ⟨⟨z.val, hY z hz⟩, hz⟩
    exact ⟨⟨y.val, ht.mem_trans y.property D.property⟩, hy,
      fun x hx => hmin ⟨x.val, hY x hx⟩ hx⟩

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative
universe u
noncomputable section

/-- Parameter-free definability for predicates with variables in I. -/
def DefP {κ : Cardinal.{u}} {I : Type} (P : (I → ↥(V κ)) → Prop) : Prop :=
  ∃ φ : language.Formula I, ∀ v, @Formula.Realize language _ (structureOn ∅ (V κ)) _ φ v ↔ P v

/-- A total function into V κ with a definable graph. The output uses the last variable. -/
def DefF {κ : Cardinal.{u}} {I : Type} (f : (I → ↥(V κ)) → ZFSet.{u}) : Prop :=
  (∀ v, f v ∈ V κ) ∧ DefP (κ := κ) (fun w : I ⊕ Fin 1 → ↥(V κ) =>
    (w (.inr 0)).val = f (w ∘ Sum.inl))

namespace DefF
variable {κ : Cardinal.{u}} {I J : Type} {f g : (I → ↥(V κ)) → ZFSet.{u}}

theorem var (i : I) : DefF (κ := κ) (fun v => (v i).val) := by
  refine ⟨fun v => (v i).property, (Term.var (.inr 0)).equal (.var (.inl i)), fun v => ?_⟩
  let := structureOn ∅ (V κ)
  rw [Formula.realize_equal]
  exact Subtype.ext_iff

theorem reindex (hf : DefF f) (ρ : I → J) :
    DefF (κ := κ) (fun w : J → ↥(V κ) => f (w ∘ ρ)) := by
  obtain ⟨φ,hφ⟩ := hf.2
  refine ⟨fun w => hf.1 _, φ.relabel (Sum.map ρ id), fun v => ?_⟩
  let := structureOn ∅ (V κ)
  rw [Formula.realize_relabel,hφ]
  rfl

theorem lift (hf : DefF f) :
    DefF (κ := κ) (fun w : I ⊕ Fin 1 → ↥(V κ) => f (w ∘ Sum.inl)) :=
  hf.reindex Sum.inl

/-- Quantify both arguments and read them through their graphs. -/
private theorem combine (hf : DefF f) (hg : DefF g)
    (P : (I → ↥(V κ)) → ZFSet.{u} → ZFSet.{u} → Prop)
    (θ : language.Formula (I ⊕ Fin 2))
    (hθ : ∀ v (w : Fin 2 → ↥(V κ)), @Formula.Realize language _ (structureOn ∅ (V κ)) _ θ
        (Sum.elim v w) ↔ P v (w 0).val (w 1).val) :
    DefP (κ := κ) (fun v => P v (f v) (g v)) := by
  obtain ⟨φ,hφ⟩ := hf.2
  obtain ⟨ψ,hψ⟩ := hg.2
  let pick (j : Fin 2) : I ⊕ Fin 1 → I ⊕ Fin 2 := Sum.elim Sum.inl (fun _ => .inr j)
  refine ⟨((φ.relabel (pick 0)) ⊓ (ψ.relabel (pick 1) ⊓ θ)).iExs (Fin 2), fun v => ?_⟩
  simp only [Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel, hφ, hψ, hθ]
  change (∃ w : Fin 2 → ↥(V κ), (w 0).val = f v ∧ (w 1).val = g v ∧
      P v (w 0).val (w 1).val) ↔ _
  constructor
  · rintro ⟨w, hf', hg', h⟩
    rwa [hf', hg'] at h
  · exact fun h => ⟨![⟨_,hf.1 v⟩, ⟨_,hg.1 v⟩], rfl, rfl, h⟩

theorem mem (hf : DefF f) (hg : DefF g) : DefP (κ := κ) (fun v => f v ∈ g v) := by
  apply combine hf hg (fun _ x y => x ∈ y)
    (Relations.formula₂ (L := language) Rel.mem (.var (.inr 0)) (.var (.inr 1)))
  intro v w
  let := structureOn ∅ (V κ)
  rw [Formula.realize_rel₂]
  rfl

theorem eq (hf : DefF f) (hg : DefF g) : DefP (κ := κ) (fun v => f v = g v) := by
  apply combine hf hg (fun _ x y => x = y) ((Term.var (.inr 0)).equal (.var (.inr 1)))
  intro v w
  let := structureOn ∅ (V κ)
  rw [Formula.realize_equal]
  exact Subtype.ext_iff

private def insertion {α : Type} (p x y : α) : language.Formula α :=
  let z : language.Term (α ⊕ Fin 1) := .var (.inr 0)
  ((Relations.formula₂ (L := language) Rel.mem z (.var (.inl p))).iff
    (z.equal (.var (.inl x)) ⊔ Relations.formula₂ (L := language) Rel.mem z
      (.var (.inl y)))).iAlls (Fin 1)

private theorem realize_insertion (W : ZFSet.{u}) (ht : W.IsTransitive) {α : Type}
    (p x y : α) (v : α → ↥W) :
    @Formula.Realize language _ (structureOn ∅ W) _ (insertion p x y) v ↔
      (v p).val = insert (v x).val (v y).val := by
  simp only [insertion, Formula.realize_iAlls, Formula.realize_iff, Formula.realize_sup,
    Formula.realize_equal, Formula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Subtype.ext_iff]
  change (∀ w : Fin 1 → ↥W, (w 0).val ∈ (v p).val ↔
    (w 0).val = (v x).val ∨ (w 0).val ∈ (v y).val) ↔ _
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_insert_iff]
    constructor
    · intro hz
      exact (h fun _ => ⟨z, ht.mem_trans hz (v p).property⟩).mp hz
    · rintro (rfl | hy)
      · exact (h fun _ => v x).mpr (Or.inl rfl)
      · exact (h fun _ => ⟨z, ht.mem_trans hy (v y).property⟩).mpr (Or.inr hy)
  · intro h w
    rw [h, ZFSet.mem_insert_iff]

theorem insert (hf : DefF f) (hg : DefF g) (hκ : κ.IsInaccessible) :
    DefF (κ := κ) (fun v => Insert.insert (f v) (g v)) := by
  refine ⟨fun v => ?_, ?_⟩
  · rw [ZFSet.mem_vonNeumann, ZFSet.rank_insert]
    exact max_lt ((Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).succ_lt
      (ZFSet.mem_vonNeumann.mp (hf.1 v))) (ZFSet.mem_vonNeumann.mp (hg.1 v))
  · exact combine hf.lift hg.lift (fun v x y => (v (.inr 0)).val = Insert.insert x y)
      (insertion (.inl (.inr 0)) (.inr 0) (.inr 1))
      (fun v w => realize_insertion (V κ) (ZFSet.isTransitive_vonNeumann _) _ _ _ _)

theorem double (hf : DefF f) (hg : DefF g) (hκ : κ.IsInaccessible) :
    DefF (κ := κ) (fun v => ({f v, g v} : ZFSet.{u})) := by
  refine ⟨fun v => ?_, ?_⟩
  · have hl := Cardinal.isSuccLimit_ord hκ.aleph0_lt.le
    rw [ZFSet.mem_vonNeumann, ZFSet.rank_pair]
    exact max_lt (hl.succ_lt (ZFSet.mem_vonNeumann.mp (hf.1 v)))
      (hl.succ_lt (ZFSet.mem_vonNeumann.mp (hg.1 v)))
  · exact combine hf.lift hg.lift (fun v x y => (v (.inr 0)).val = ({x, y} : ZFSet.{u}))
      (two (.inl (.inr 0)) (.inr 0) (.inr 1))
      (fun v w => realize_two (V κ) (ZFSet.isTransitive_vonNeumann _) _ _ _ _)

theorem pair (hf : DefF f) (hg : DefF g) (hκ : κ.IsInaccessible) :
    DefF (κ := κ) (fun v => ZFSet.pair (f v) (g v)) := by
  have h := (hf.double hf hκ).double (hf.double hg hκ) hκ
  simp only [ZFSet.pair_eq_singleton] at h
  exact h

end DefF
end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative
universe u
noncomputable section

variable {κ : Cardinal.{u}} {I J : Type}

namespace DefP

variable {P Q : (I → ↥(V κ)) → Prop}

theorem congr (h : DefP P) (e : ∀ v, P v ↔ Q v) : DefP Q := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun v => (hφ v).trans (e v)⟩

theorem and (hp : DefP P) (hq : DefP Q) : DefP (fun v => P v ∧ Q v) := by
  obtain ⟨φ, hφ⟩ := hp
  obtain ⟨ψ, hψ⟩ := hq
  refine ⟨φ ⊓ ψ, fun v => ?_⟩
  simp only [Formula.realize_inf, hφ, hψ]

theorem or (hp : DefP P) (hq : DefP Q) : DefP (fun v => P v ∨ Q v) := by
  obtain ⟨φ, hφ⟩ := hp
  obtain ⟨ψ, hψ⟩ := hq
  refine ⟨φ ⊔ ψ, fun v => ?_⟩
  simp only [Formula.realize_sup, hφ, hψ]

theorem imp (hp : DefP P) (hq : DefP Q) : DefP (fun v => P v → Q v) := by
  obtain ⟨φ, hφ⟩ := hp
  obtain ⟨ψ, hψ⟩ := hq
  refine ⟨φ.imp ψ, fun v => ?_⟩
  simp only [Formula.realize_imp, hφ, hψ]

theorem iff (hp : DefP P) (hq : DefP Q) : DefP (fun v => P v ↔ Q v) := by
  obtain ⟨φ, hφ⟩ := hp
  obtain ⟨ψ, hψ⟩ := hq
  refine ⟨φ.iff ψ, fun v => ?_⟩
  simp only [Formula.realize_iff, hφ, hψ]

theorem not (hp : DefP P) : DefP (fun v => ¬ P v) := by
  obtain ⟨φ, hφ⟩ := hp
  refine ⟨φ.not, fun v => ?_⟩
  simp only [Formula.realize_not, hφ]

theorem alls [Finite J] {B : (I ⊕ J → ↥(V κ)) → Prop} (h : DefP B) :
    DefP (κ := κ) (fun v : I → ↥(V κ) => ∀ w, B (Sum.elim v w)) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.iAlls J, fun v => ?_⟩
  simp only [Formula.realize_iAlls, hφ]

theorem exs [Finite J] {B : (I ⊕ J → ↥(V κ)) → Prop} (h : DefP B) :
    DefP (κ := κ) (fun v : I → ↥(V κ) => ∃ w, B (Sum.elim v w)) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.iExs J, fun v => ?_⟩
  simp only [Formula.realize_iExs, hφ]

theorem all {B : (I ⊕ Fin 1 → ↥(V κ)) → Prop} (h : DefP B) :
    DefP (κ := κ) (fun v : I → ↥(V κ) => ∀ x : V κ, B (Sum.elim v (fun _ => x))) := by
  apply h.alls.congr
  intro v
  constructor
  · exact fun t x => t (fun _ => x)
  · intro t w
    have e : w = fun _ => w 0 := funext fun i => congrArg w (Subsingleton.elim i 0)
    rw [e]
    exact t (w 0)

theorem ex {B : (I ⊕ Fin 1 → ↥(V κ)) → Prop} (h : DefP B) :
    DefP (κ := κ) (fun v : I → ↥(V κ) => ∃ x : V κ, B (Sum.elim v (fun _ => x))) := by
  apply h.exs.congr
  intro v
  constructor
  · rintro ⟨w, hw⟩
    have e : w = fun _ => w 0 := funext fun i => congrArg w (Subsingleton.elim i 0)
    exact ⟨w 0, e ▸ hw⟩
  · rintro ⟨x, hx⟩
    exact ⟨fun _ => x, hx⟩

end DefP

variable {D A z R T m k b x y e : (I → ↥(V κ)) → ZFSet.{u}}
  {t : Fin 6 → (I → ↥(V κ)) → ZFSet.{u}}

theorem DefF.key (hm : DefF m) (hk : DefF k) (hx : DefF x) (he : DefF e)
    (hκ : κ.IsInaccessible) : DefF (fun v => key (m v) (k v) (x v) (e v)) :=
  (hm.pair hk hκ).pair (hx.pair he hκ) hκ

theorem DefF.node (hb : DefF b) (hx : DefF x) (hy : DefF y) (hκ : κ.IsInaccessible) :
    DefF (fun v => node (b v) (x v) (y v)) :=
  hb.pair (hx.pair hy hκ) hκ

/-- All six local truth clauses use the same six tag parameters. -/
theorem DefP.clause (hκ : κ.IsInaccessible)
    (hD : DefF D) (hA : DefF A) (hR : DefF R) (hT : DefF T) (ht : ∀ i, DefF (t i))
    (hm : DefF m) (hk : DefF k) (hb : DefF b) (hx : DefF x) (hy : DefF y) (he : DefF e) :
    DefP (fun v => clause (V κ) (D v) (A v) (R v) (T v) (fun i => t i v)
      (m v) (k v) (b v) (x v) (y v) (e v)) := by
  have hz := (hm.key hk (hb.node hx hy hκ) he hκ).mem hT
  have hl := hm.key hk hx he hκ
  have hr := hm.key hk hy he hκ
  have hw := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)
  have hv := DefF.var (κ := κ) (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have px := hx.lift.pair hw hκ
  have readX := px.mem he.lift
  have readY := (hy.lift.pair hw hκ).mem he.lift
  have hc := hm.lift.key (hk.lift.insert hk.lift hκ) hy.lift (px.insert he.lift hκ) hκ
  have dom := hw.mem hD.lift
  have c₀ := (hb.eq (ht 0)).and hz.not
  have c₁ := (hb.eq (ht 1)).and (hz.iff (readX.and readY).ex)
  have c₂ := (hb.eq (ht 2)).and (hz.iff
    ((px.lift.mem he.lift.lift).and (((hy.lift.lift.pair hv hκ).mem he.lift.lift).and
      (hw.lift.mem hv))).ex.ex)
  have c₃ := (hb.eq (ht 3)).and (hz.iff (readX.and (hw.mem hA.lift)).ex)
  have c₄ := (hb.eq (ht 4)).and ((hl.mem hR).and ((hr.mem hR).and
    (hz.iff ((hl.mem hT).imp (hr.mem hT)))))
  have c₅ := (hb.eq (ht 5)).and ((dom.imp (hc.mem hR.lift)).all.and
    (hz.iff (dom.imp (hc.mem hT.lift)).all))
  exact c₀.or (c₁.or (c₂.or (c₃.or (c₄.or c₅))))

theorem DefP.rules (hκ : κ.IsInaccessible)
    (hD : DefF D) (hA : DefF A) (hR : DefF R) (hT : DefF T) (ht : ∀ i, DefF (t i)) :
    DefP (fun v => Rules (V κ) (D v) (A v) (R v) (T v) (fun i => t i v)) := by
  let ρ : I → I ⊕ Fin 6 := Sum.inl
  have f (i : Fin 6) := DefF.var (κ := κ) (I := I ⊕ Fin 6) (.inr i)
  have hc := DefP.clause (t := fun i v => t i (v ∘ ρ)) hκ
    (hD.reindex ρ) (hA.reindex ρ) (hR.reindex ρ) (hT.reindex ρ) (fun i => (ht i).reindex ρ)
    (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
  have hz := ((f 0).key (f 1) ((f 2).node (f 3) (f 4) hκ) (f 5) hκ).mem (hR.reindex ρ)
  apply (hz.imp hc).alls.congr
  intro v
  exact ⟨fun h m k b x y e => h ![m,k,b,x,y,e],
    fun h w => h (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)⟩

theorem DefP.valid (hκ : κ.IsInaccessible)
    (hD : DefF D) (hA : DefF A) (hz : DefF z) (ht : ∀ i, DefF (t i)) :
    DefP (fun v => ValidAt (V κ) (D v) (A v) (z v) (fun i => t i v)) := by
  let ρ : I → I ⊕ Fin 2 := Sum.inl
  have hR := DefF.var (κ := κ) (I := I ⊕ Fin 2) (.inr 0)
  have hT := DefF.var (κ := κ) (I := I ⊕ Fin 2) (.inr 1)
  have hr := DefP.rules (t := fun i v => t i (v ∘ ρ)) hκ (hD.reindex ρ) (hA.reindex ρ)
    hR hT (fun i => (ht i).reindex ρ)
  apply (hr.and (((hz.reindex ρ).mem hR).and ((hz.reindex ρ).mem hT))).exs.congr
  intro v
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w 0, w 1, hw⟩
  · rintro ⟨R, T, h⟩
    exact ⟨![R,T], h⟩

/-- The variables are the domain, unary predicate, input row, and six constructor tags. -/
theorem valid_formula (hκ : κ.IsInaccessible) :
    ∃ φ : language.Formula (Fin 9), ∀ v : Fin 9 → ↥(V κ),
      @Formula.Realize language _ (structureOn ∅ (V κ)) _ φ v ↔
        ValidAt (V κ) (v 0).val (v 1).val (v 2).val (fun i => (v (Fin.natAdd 3 i)).val) :=
  DefP.valid (t := fun i (v : Fin 9 → ↥(V κ)) => (v (Fin.natAdd 3 i)).val)
    hκ (DefF.var 0) (DefF.var 1) (DefF.var 2) (fun i => DefF.var (Fin.natAdd 3 i))

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {κ : Cardinal.{u}} {W A D R T : ZFSet.{u}} {m k : ℕ}

variable {I : Type}

theorem DefF.numeral_const (hκ : κ.IsInaccessible) (n : ℕ) :
    DefF (κ := κ) (I := I) (fun _ => numeral n) := by
  induction n with
  | zero =>
    refine ⟨fun _ => nat_mem hκ 0, zeroFormula.relabel (fun _ => .inr 0), fun w => ?_⟩
    let := structureOn ∅ (V κ)
    rw [Formula.realize_relabel]
    have he : numeral.{u} 0 = ∅ := by simp [numeral]
    rw [he]
    exact realize_zeroFormula ∅ (V κ) (ZFSet.isTransitive_vonNeumann _) (w (.inr 0))
  | succ n ih =>
    have he : numeral.{u} (n+1) = Insert.insert (numeral n) (numeral n) := by
      unfold numeral
      rw [Nat.cast_succ, Ordinal.toZFSet_add_one]
    rw [he]
    exact ih.insert ih hκ

theorem DefP.sat (hκ : κ.IsInaccessible) {d a z : (I → ↥(V κ)) → ZFSet.{u}}
    (hd : DefF d) (ha : DefF a) (hz : DefF z) :
    DefP (fun v => ValidAt (V κ) (d v) (a v) (z v) tags) :=
  DefP.valid (t := fun i _ => tags i) hκ hd ha hz (fun i => DefF.numeral_const hκ i.val)

private theorem sat_def (hκ : κ.IsInaccessible) :
    DefP (fun v : Fin 3 → ↥(V κ) => ValidAt (V κ) (v 0).val (v 1).val (v 2).val tags) :=
  DefP.sat hκ (DefF.var 0) (DefF.var 1) (DefF.var 2)

/-- One pure membership formula for all domains, all predicate sets,
all formula codes and all finite environments in this V κ. -/
def satFormula (hκ : κ.IsInaccessible) : language.Formula (Fin 3) := (sat_def hκ).choose

theorem realize_sat (hκ : κ.IsInaccessible) (d a z : V κ) :
    @Formula.Realize language _ (structureOn ∅ (V κ)) _ (satFormula hκ) ![d,a,z] ↔
      ValidAt (V κ) d.val a.val z.val tags :=
  (sat_def hκ).choose_spec ![d,a,z]

theorem satisfaction (hκ : κ.IsInaccessible) (hd : D ∈ V κ) (ha : A ∈ V κ)
    (φ : language.BoundedFormula (Fin m) k) (v : Fin m → ↥D) (w : Fin k → ↥D) :
    @Formula.Realize language _ (structureOn ∅ (V κ)) _ (satFormula hκ)
      ![⟨D,hd⟩, ⟨A,ha⟩, ⟨row φ v w, row_mem φ v w hκ hd⟩] ↔
    @BoundedFormula.Realize language _ (structureOn A D) _ _ φ v w :=
  (realize_sat hκ _ _ _).trans (validAt_iff hκ hd A φ v w)

/-- All assignments to the ordinal variable are taken in the literal
membership structure. These are exactly the ordinals below κ. -/
theorem internal_ordinal (κ : Cardinal.{u}) (x : V κ) :
    @Formula.Realize language _ (structureOn ∅ (V κ)) _ ordinalFormula ![x] ↔
      ∃! a : Ordinal.{u}, a < κ.ord ∧ x.val = a.toZFSet := by
  have h := realize_ordinalFormula ∅ (V κ) (ZFSet.isTransitive_vonNeumann _) x
  rw [show (![x] : Fin 1 → ↥(V κ)) = Fin.cons x Fin.elim0 by
    funext i; rw [Fin.eq_zero i]; rfl, h]
  constructor
  · intro ho
    refine ⟨x.val.rank, ⟨ZFSet.mem_vonNeumann.mp x.property, ho.toZFSet_rank_eq.symm⟩, ?_⟩
    rintro b ⟨_, he⟩
    rw [he, Ordinal.rank_toZFSet]
  · rintro ⟨a, ⟨_, he⟩, _⟩
    rw [he]
    exact ZFSet.isOrdinal_toZFSet _

end
end IU.CardinalFoundation.Inside


namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative
open scoped Cardinal
universe u
noncomputable section

variable {κ : Cardinal.{u}} {I : Type u} {n : ℕ}

abbrev natCode (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet

theorem natCode_injective : Function.Injective natCode.{u} :=
  fun _ _ e => Nat.cast_injective (Ordinal.toZFSet_injective e)

/-- Store the whole ordered tuple as the graph on ordinal positions 0 through n−1. -/
def argumentGraph (c : Fin n → ZFSet.{u}) : ZFSet.{u} :=
  graph (fun i : ULift.{u} (Fin n) => natCode i.down.val) (fun i => c i.down)

theorem mem_argumentGraph {c : Fin n → ZFSet.{u}} (i : Fin n) (y : ZFSet.{u}) :
    ZFSet.pair (natCode i.val) y ∈ argumentGraph c ↔ y = c i := by
  rw [argumentGraph, pair_mem_graph]
  constructor
  · rintro ⟨j, eq, hy⟩
    exact hy.symm.trans (congrArg c (Fin.val_injective (natCode_injective eq)))
  · rintro rfl
    exact ⟨⟨i⟩, rfl, rfl⟩

theorem argumentGraph_injective : Function.Injective (argumentGraph.{u} (n := n)) := by
  intro c d h
  funext i
  exact (mem_argumentGraph (c := d) i (c i)).mp
    (h ▸ (mem_argumentGraph (c := c) i (c i)).mpr rfl)

/-- Variable nodes have tag zero. Function nodes have tag one, arity, the
syntax tree of the defining formula and the graph of the recursive argument codes. -/
def termCode (e : I → ZFSet.{u}) : skolemLanguage.{u}.Term I → ZFSet.{u}
  | .var i => ZFSet.pair (natCode 0) (e i)
  | @Term.func _ _ n k t => ZFSet.pair (natCode 1) (ZFSet.pair (natCode n)
      (ZFSet.pair (syntaxCode k.down) (argumentGraph fun i => termCode e (t i))))

theorem termCode_injective {e : I → ZFSet.{u}} (he : Function.Injective e) :
    Function.Injective (termCode e) := by
  intro t
  induction t with
  | var i =>
    rintro (_ | ⟨k, t⟩) h <;> simp only [termCode, ZFSet.pair_inj] at h
    · exact congrArg Term.var (he h.2)
    · exact (Nat.zero_ne_one (natCode_injective h.1)).elim
  | @func n k t ih =>
    intro r h
    cases r with
    | var j =>
      simp only [termCode, ZFSet.pair_inj] at h
      exact (Nat.zero_ne_one (natCode_injective h.1.symm)).elim
    | @func m l r =>
      simp only [termCode, ZFSet.pair_inj] at h
      have hn := natCode_injective h.2.1
      subst m
      have hk : k = l := ULift.down_injective
        (syntaxCode_injective h.2.2.1)
      have ht := argumentGraph_injective h.2.2.2
      exact congrArg₂ Term.func hk (funext fun i => ih i (congrFun ht i))

theorem argumentGraph_mem (hκ : κ.IsInaccessible) {c : Fin n → ZFSet.{u}}
    (hc : ∀ i, c i ∈ V κ) : argumentGraph c ∈ V κ := by
  unfold argumentGraph
  exact graph_mem hκ ((Cardinal.lt_aleph0_iff_finite.mpr inferInstance).trans hκ.aleph0_lt)
    (fun _ => nat_mem hκ _) (fun i => hc i.down)

theorem syntax_in_V (hκ : κ.IsInaccessible) {m k : ℕ} (φ : language.BoundedFormula (Fin m) k) :
    syntaxCode φ ∈ V κ := by
  have lt : (Ordinal.omega0 : Ordinal.{u}) < κ.ord := by
    rw [Cardinal.lt_ord, Ordinal.card_omega0]
    exact hκ.aleph0_lt
  exact (ZFSet.isTransitive_vonNeumann _).mem_trans (syntaxCode_mem φ) (ZFSet.vonNeumann_mem_of_lt lt)

theorem termCode_mem (hκ : κ.IsInaccessible) {e : I → ZFSet.{u}}
    (he : ∀ i, e i ∈ V κ) (t : skolemLanguage.{u}.Term I) : termCode e t ∈ V κ := by
  induction t with
  | var i => exact pair_mem hκ (nat_mem hκ _) (he i)
  | func k t ih =>
    rw [termCode]
    exact pair_mem hκ (nat_mem hκ _) (pair_mem hκ (nat_mem hκ _)
      (pair_mem hκ (syntax_in_V hκ k.down) (argumentGraph_mem hκ ih)))

/-- Generator positions and the ordinal names up to and including γ have disjoint tags. -/
def variableCode (a γ : Ordinal.{u}) : a.ToType ⊕ (γ + 1).ToType → ZFSet.{u}
  | .inl i => ZFSet.pair (natCode 0) (i : Ordinal).toZFSet
  | .inr j => ZFSet.pair (natCode 1) (j : Ordinal).toZFSet

theorem variableCode_injective (a γ : Ordinal.{u}) : Function.Injective (variableCode a γ) := by
  rintro (i | i) (j | j) h <;> simp only [variableCode, ZFSet.pair_inj] at h
  · exact congrArg Sum.inl (ord_domain_injective a h.2)
  · exact (Nat.zero_ne_one (natCode_injective h.1)).elim
  · exact (Nat.zero_ne_one (natCode_injective h.1.symm)).elim
  · exact congrArg Sum.inr (ord_domain_injective (γ + 1) h.2)

theorem variableCode_mem (hκ : κ.IsInaccessible) {a γ : Ordinal.{u}}
    (ha : a < κ.ord) (hγ : γ < κ.ord) (i : a.ToType ⊕ (γ + 1).ToType) :
    variableCode a γ i ∈ V κ := by
  cases i with
  | inl i => exact pair_mem hκ (nat_mem hκ _) (ord_mem (i.toOrd.property.trans ha))
  | inr i =>
    have h := (Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).add_one_lt hγ
    exact pair_mem hκ (nat_mem hκ _) (ord_mem (i.toOrd.property.trans h))

end
end IU.CardinalFoundation.Inside


namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal
universe u
noncomputable section

variable {κ : Cardinal.{u}} {a γ : Ordinal.{u}}

abbrev bankTermCode (a γ : Ordinal.{u}) := termCode (variableCode a γ)

def termDomain (a γ : Ordinal.{u}) := ZFSet.range (bankTermCode a γ)

theorem parameter_card_lt (hκ : κ.IsInaccessible) (hγ : γ < κ.ord) :
    #(γ + 1).ToType < κ := by
  rw [Cardinal.mk_toType]
  exact Cardinal.lt_ord.mp ((Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).add_one_lt hγ)

theorem term_card_lt (hκ : κ.IsInaccessible) (hγ : γ < κ.ord) (ha : a < κ.ord) :
    #(Terms skolemLanguage.{u} (γ + 1).ToType a) < κ := by
  refine Term.card_le.trans_lt (max_lt hκ.aleph0_lt ?_)
  simp only [Cardinal.mk_sum, Cardinal.lift_id]
  exact Cardinal.add_lt_of_lt hκ.aleph0_lt.le
    (Cardinal.add_lt_of_lt hκ.aleph0_lt.le
      (by rw [Cardinal.mk_toType]; exact Cardinal.lt_ord.mp ha) (parameter_card_lt hκ hγ))
    (small_skolemLanguage hκ)

theorem termDomain_mem (hκ : κ.IsInaccessible) (hγ : γ < κ.ord) (ha : a < κ.ord) :
    termDomain a γ ∈ V κ :=
  range_mem hκ (term_card_lt hκ hγ ha) _ (termCode_mem hκ (variableCode_mem hκ ha hγ))

variable {X : ZFSet.{u}} [skolemLanguage.{u}.Structure ↥X]
  (B : Bank skolemLanguage.{u} X (γ + 1).ToType)

/-- A class is represented by the set of codes of all its representatives. -/
def qcode (q : B.Model a) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ t, bankTermCode a γ t = z ∧ Quotient.mk (B.termSetoid a) t = q)
    (termDomain a γ)

theorem mem_qcode (t : Terms skolemLanguage.{u} (γ + 1).ToType a) (q : B.Model a) :
    bankTermCode a γ t ∈ qcode B q ↔ Quotient.mk (B.termSetoid a) t = q := by
  rw [qcode, ZFSet.mem_sep]
  constructor
  · rintro ⟨-, r, er, hr⟩
    rwa [← termCode_injective (variableCode_injective a γ) er]
  · exact fun h => ⟨ZFSet.mem_range_self t, t, rfl, h⟩

theorem qcode_injective (a : Ordinal.{u}) : Function.Injective (qcode B (a := a)) := by
  intro q r h
  have hm := (mem_qcode B q.out q).mpr q.out_eq
  rw [h, mem_qcode, Quotient.out_eq] at hm
  exact hm

def qDomain (a : Ordinal.{u}) := ZFSet.range (qcode B (a := a))

/-- Only pairs of actual classes can occur in the relation. -/
def qRelation (a : Ordinal.{u}) :=
  ZFSet.sep (fun z => ∃ p q : B.Model a, z = ZFSet.pair (qcode B p) (qcode B q) ∧ B.Mem a p q)
    ((qDomain B a).prod (qDomain B a))

theorem qRelation_subset (a : Ordinal.{u}) :
    qRelation B a ⊆ (qDomain B a).prod (qDomain B a) := ZFSet.sep_subset

theorem pair_mem_qRelation (p q : B.Model a) :
    ZFSet.pair (qcode B p) (qcode B q) ∈ qRelation B a ↔ B.Mem a p q := by
  rw [qRelation, ZFSet.mem_sep]
  constructor
  · rintro ⟨-, p', q', e, h⟩
    obtain ⟨el, er⟩ := ZFSet.pair_inj.mp e
    rwa [qcode_injective B a el, qcode_injective B a er]
  · exact fun h => ⟨ZFSet.pair_mem_prod.mpr
      ⟨ZFSet.mem_range_self p, ZFSet.mem_range_self q⟩, p, q, rfl, h⟩

def qIso (a : Ordinal.{u}) :
    B.Mem a ≃r (fun x y : qDomain B a => ZFSet.pair x.val y.val ∈ qRelation B a) where
  toEquiv := Equiv.ofBijective (fun q => ⟨qcode B q, ZFSet.mem_range_self q⟩) (by
    constructor
    · exact fun _ _ e => qcode_injective B a (congrArg Subtype.val e)
    · intro x
      obtain ⟨q, he⟩ := ZFSet.mem_range.mp x.property
      exact ⟨q, Subtype.ext he⟩)
  map_rel_iff' := by intro p q; exact pair_mem_qRelation B p q

theorem qRelation_wf (a : Ordinal.{u}) :
    WellFounded (fun x y : qDomain B a => ZFSet.pair x.val y.val ∈ qRelation B a) :=
  (qIso B a).symm.toRelEmbedding.wellFounded (IUActualIndiscernibleTermWellFounded B a)

variable (hκ : κ.IsInaccessible) (hγ : γ < κ.ord) (ha : a < κ.ord)
include hκ hγ ha in
theorem qDomain_mem : qDomain B a ∈ V κ := by
  have sub : qDomain B a ⊆ (termDomain a γ).powerset := by
    intro x hx
    obtain ⟨q, rfl⟩ := ZFSet.mem_range.mp hx
    exact ZFSet.mem_powerset.mpr ZFSet.sep_subset
  exact ZFSet.mem_vonNeumann_of_subset sub (power_mem hκ (termDomain_mem hκ hγ ha))

include hκ hγ ha in
theorem qRelation_mem : qRelation B a ∈ V κ :=
  ZFSet.mem_vonNeumann_of_subset (qRelation_subset B a)
    (prod_mem hκ (qDomain_mem B hκ hγ ha) (qDomain_mem B hκ hγ ha))

/-- This is the subset-minimum formula interpreted over V κ with the two
actual set parameters, using the original quotient well-foundedness proof. -/
theorem qRelation_realize :
    @Formula.Realize language _ (structureOn ∅ (V κ)) _ wfFormula
      ![⟨qDomain B a, qDomain_mem B hκ hγ ha⟩, ⟨qRelation B a, qRelation_mem B hκ hγ ha⟩] := by
  apply (realize_wf (V κ) (ZFSet.isTransitive_vonNeumann _) _ _
    (fun _ h => ZFSet.mem_vonNeumann_of_subset h (qDomain_mem B hκ hγ ha))).mpr
  exact qRelation_wf B a

/-- The graph of the quotient projection on the set of all term codes. -/
def quotientGraph (a : Ordinal.{u}) : ZFSet.{u} :=
  graph (bankTermCode a γ) (fun t => qcode B (Quotient.mk (B.termSetoid a) t))

theorem quotientGraph_isFunc (a : Ordinal.{u}) :
    ZFSet.IsFunc (termDomain a γ) (qDomain B a) (quotientGraph B a) :=
  graph_isFunc (termCode_injective (variableCode_injective a γ))
    (fun t => ZFSet.mem_range_self (Quotient.mk (B.termSetoid a) t))

theorem pair_mem_quotientGraph (t : Terms skolemLanguage.{u} (γ + 1).ToType a) (y : ZFSet.{u}) :
    ZFSet.pair (bankTermCode a γ t) y ∈ quotientGraph B a ↔
      qcode B (Quotient.mk (B.termSetoid a) t) = y :=
  graph_read (termCode_injective (variableCode_injective a γ)) _ t y

include hκ hγ ha in
theorem quotientGraph_mem : quotientGraph B a ∈ V κ :=
  (ZFSet.isTransitive_vonNeumann _).mem_trans
    (ZFSet.mem_funs.mpr (quotientGraph_isFunc B a))
    (funs_mem hκ (termDomain_mem hκ hγ ha) (qDomain_mem B hκ hγ ha))

/-- The original collapse, with its inputs represented by the full classes. -/
def collapseGraph (a : Ordinal.{u}) : ZFSet.{u} := graph (qcode B (a := a)) B.collapse

theorem collapseGraph_isFunc (a : Ordinal.{u}) :
    ZFSet.IsFunc (qDomain B a) (B.hull a) (collapseGraph B a) :=
  graph_isFunc (qcode_injective B a) (fun q => ZFSet.mem_range_self q)

theorem pair_mem_collapseGraph (q : B.Model a) (y : ZFSet.{u}) :
    ZFSet.pair (qcode B q) y ∈ collapseGraph B a ↔ B.collapse q = y :=
  graph_read (qcode_injective B a) _ q y

include hκ hγ ha in
theorem collapseGraph_mem : collapseGraph B a ∈ V κ :=
  (ZFSet.isTransitive_vonNeumann _).mem_trans
    (ZFSet.mem_funs.mpr (collapseGraph_isFunc B a))
    (funs_mem hκ (qDomain_mem B hκ hγ ha)
      (B.hull_mem_vonNeumann hκ (parameter_card_lt hκ hγ) (small_skolemLanguage hκ) ha))

variable {s : skolemLanguage.{u}.Functions 2} (hs : Separates X s)

/-- With separation, this graph realizes an isomorphism onto the transitive hull. -/
def codedCollapseIso (a : Ordinal.{u}) :
    (fun x y : qDomain B a => ZFSet.pair x.val y.val ∈ qRelation B a) ≃r
      (fun x y : B.hull a => x.val ∈ y.val) :=
  (qIso B a).symm.trans (B.collapseIso hs a)

theorem collapseGraph_iff_iso (x : qDomain B a) (y : B.hull a) :
    ZFSet.pair x.val y.val ∈ collapseGraph B a ↔ codedCollapseIso B hs a x = y := by
  obtain ⟨q, rfl⟩ := (qIso B a).surjective x
  change ZFSet.pair (qcode B q) y.val ∈ collapseGraph B a ↔
    B.collapseIso hs a ((qIso B a).symm (qIso B a q)) = y
  rw [pair_mem_collapseGraph, RelIso.symm_apply_apply, Subtype.ext_iff]
  rfl

end
end IU.CardinalFoundation.Inside


namespace IU.CardinalFoundation.Inside

open Relative IndiscernibleTerms
open scoped Cardinal
universe u
noncomputable section

variable {κ : Cardinal.{u}} {γ : Ordinal.{u}}

abbrev TestIndex (γ : Ordinal.{u}) := Bank.Test skolemLanguage.{u} (γ + 1).ToType

/-- Tuple slots use tag zero and finite indices. Names carry tag one and the
actual ordinal, even when its value is also a finite ordinal. -/
def testVariable (γ : Ordinal.{u}) (n : ℕ) : Fin n ⊕ (γ + 1).ToType → ZFSet.{u}
  | .inl i => freeKey i.val
  | .inr j => ZFSet.pair (numeral 1) (j : Ordinal).toZFSet

theorem testVariable_injective (γ : Ordinal.{u}) (n : ℕ) :
    Function.Injective (testVariable γ n) := by
  rintro (i | i) (j | j) h <;> simp only [testVariable, freeKey, ZFSet.pair_inj, num_eq] at h
  · exact congrArg Sum.inl (Fin.ext h.2)
  · exact (Nat.zero_ne_one h.1).elim
  · exact (Nat.zero_ne_one h.1.symm).elim
  · exact congrArg Sum.inr (ord_domain_injective (γ + 1) h.2)

theorem testVariable_mem (hκ : κ.IsInaccessible) (hγ : γ < κ.ord)
    (n : ℕ) (i : Fin n ⊕ (γ + 1).ToType) : testVariable γ n i ∈ V κ := by
  cases i with
  | inl i => exact pair_mem hκ (nat_mem hκ _) (nat_mem hκ _)
  | inr i =>
    have h := (Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).add_one_lt hγ
    exact pair_mem hκ (nat_mem hκ _) (ord_mem (i.toOrd.property.trans h))

/-- A test records the tuple length, the number of formula inputs, the formula
tree and the ordered graph of the corresponding Skolem term trees. -/
def testCode (γ : Ordinal.{u}) : TestIndex γ → ZFSet.{u}
  | ⟨n, m, φ, ts⟩ => key (numeral n) (numeral m) (syntaxCode φ)
      (argumentGraph fun i => termCode (testVariable γ n) (ts i))

theorem testCode_injective (γ : Ordinal.{u}) : Function.Injective (testCode γ) := by
  rintro ⟨n, m, φ, ts⟩ ⟨n', m', ψ, rs⟩ h
  simp only [testCode, key, ZFSet.pair_inj, num_eq] at h
  obtain ⟨⟨rfl, rfl⟩, hφ, ht⟩ := h
  obtain rfl := syntaxCode_injective hφ
  have eq : ts = rs := funext fun i =>
    termCode_injective (testVariable_injective γ n) (congrFun (argumentGraph_injective ht) i)
  rw [eq]

theorem testCode_mem (hκ : κ.IsInaccessible) (hγ : γ < κ.ord) (t : TestIndex γ) :
    testCode γ t ∈ V κ := by
  obtain ⟨n, m, φ, ts⟩ := t
  exact pair_mem hκ (pair_mem hκ (nat_mem hκ n) (nat_mem hκ m))
    (pair_mem hκ (syntax_in_V hκ φ) (argumentGraph_mem hκ
      (fun i => termCode_mem hκ (testVariable_mem hκ hγ n) (ts i))))

def testUniverse (γ : Ordinal.{u}) := ZFSet.range (testCode γ)

theorem testUniverse_mem (hκ : κ.IsInaccessible) (hγ : γ < κ.ord) :
    testUniverse γ ∈ V κ :=
  range_mem hκ (Bank.test_card_lt hκ (parameter_card_lt hκ hγ) (small_skolemLanguage hκ))
    (testCode γ) (testCode_mem hκ hγ)

variable {X : ZFSet.{u}} [skolemLanguage.{u}.Structure ↥X]
  (B : Bank skolemLanguage.{u} X (γ + 1).ToType) (A : ZFSet.{u})

def testTruth : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ t, testCode γ t = z ∧ B.truth A t) (testUniverse γ)

theorem testTruth_mem (hκ : κ.IsInaccessible) (hγ : γ < κ.ord) :
    testTruth B A ∈ V κ :=
  ZFSet.mem_vonNeumann_of_subset ZFSet.sep_subset (testUniverse_mem hκ hγ)

theorem testCode_mem_truth (t : TestIndex γ) :
    testCode γ t ∈ testTruth B A ↔ B.truth A t := by
  constructor
  · intro h
    obtain ⟨-, s, he, hs⟩ := ZFSet.mem_sep.mp h
    exact testCode_injective γ he ▸ hs
  · exact fun h => ZFSet.mem_sep.mpr ⟨ZFSet.mem_range_self t, t, rfl, h⟩

/-- Pair each structural code with the ordinal assigned by the original
numbering. Both truth sets give the same answer for that very test. -/
theorem testTruth_numbering (hκ : κ.IsInaccessible) (hγ : γ < κ.ord) :
    ∃ δ < κ.ord, ∃ (code : TestIndex γ ↪ δ.ToType) (S G : ZFSet.{u}),
      S ∈ V κ ∧ S ⊆ δ.toZFSet ∧ G ∈ V κ ∧ ZFSet.IsFunc (testUniverse γ) δ.toZFSet G ∧
      (∀ t z, ZFSet.pair (testCode γ t) z ∈ G ↔ (code t : Ordinal).toZFSet = z) ∧
      ∀ t, testCode γ t ∈ testTruth B A ↔ (code t : Ordinal).toZFSet ∈ S := by
  obtain ⟨δ, hδ, code, S, hs, sub, read⟩ :=
    B.truth_code A hκ (parameter_card_lt hκ hγ) (small_skolemLanguage hκ)
  let f := fun t => (code t : Ordinal).toZFSet
  have hf : ∀ t, f t ∈ δ.toZFSet :=
    fun t => Ordinal.toZFSet_mem_toZFSet_iff.mpr (code t).toOrd.property
  have hg : ZFSet.IsFunc (testUniverse γ) δ.toZFSet (graph (testCode γ) f) :=
    graph_isFunc (testCode_injective γ) hf
  refine ⟨δ, hδ, code, S, graph (testCode γ) f, hs, sub, ?_, hg,
    graph_read (testCode_injective γ) f, fun t => (testCode_mem_truth B A t).trans (read t).symm⟩
  exact (ZFSet.isTransitive_vonNeumann _).mem_trans (ZFSet.mem_funs.mpr hg)
    (funs_mem hκ (testUniverse_mem hκ hγ) (ord_mem hδ))

end
end IU.CardinalFoundation.Inside


namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {κ : Cardinal.{u}} {D : ZFSet.{u}}

/-- The entire space of assignments of any fixed finite length. -/
theorem finiteSpace_mem (hκ : κ.IsInaccessible) (hD : D ∈ V κ) (n : ℕ) :
    ZFSet.funs (numeral n) D ∈ V κ := funs_mem hκ (nat_mem hκ n) hD

def finiteAssignments (D : ZFSet.{u}) :=
  ZFSet.iUnion fun n : ℕ => ZFSet.funs (numeral n) D

theorem finiteAssignments_mem (hκ : κ.IsInaccessible) (hD : D ∈ V κ) :
    finiteAssignments D ∈ V κ := by
  refine ZFSet.mem_vonNeumann_of_subset ?_ (power_mem hκ (prod_mem hκ (omega_mem hκ) hD))
  intro G hG
  obtain ⟨n, hn⟩ := ZFSet.mem_iUnion.mp hG
  apply ZFSet.mem_powerset.mpr
  intro z hz
  obtain ⟨i, hi, y, hy, rfl⟩ := ZFSet.mem_prod.mp ((ZFSet.mem_funs.mp hn).1 hz)
  exact ZFSet.pair_mem_prod.mpr ⟨(ZFSet.isOrdinal_toZFSet ω).mem_trans hi (numeral_mem_omega n), hy⟩

/-- Function symbols carry their arity and defining syntax. The two basic
relation symbols have distinct arities and share a separate tag. -/
def skolemSymbolCode : skolemLanguage.{u}.Symbols → ZFSet.{u}
  | .inl ⟨n, k⟩ => ZFSet.pair (numeral 0) (ZFSet.pair (numeral n) (syntaxCode k.down))
  | .inr ⟨n, _⟩ => ZFSet.pair (numeral 1) (numeral n)

private theorem relation_unique {n : ℕ} (p q : skolemLanguage.{u}.Relations n) : p = q := by
  apply ULift.down_injective
  have h : Subsingleton (Rel n) := by
    constructor
    intro x y
    cases x <;> cases y <;> rfl
  exact h.elim p.down q.down

theorem skolemSymbolCode_injective : Function.Injective skolemSymbolCode.{u} := by
  rintro (⟨m, k⟩ | ⟨m, k⟩) (⟨n, l⟩ | ⟨n, l⟩) h <;>
    simp only [skolemSymbolCode, ZFSet.pair_inj, num_eq] at h
  · obtain ⟨-, rfl, eq⟩ := h
    have e : k = l := ULift.down_injective (syntaxCode_injective eq)
    rw [e]
  · exact (Nat.zero_ne_one h.1).elim
  · exact (Nat.zero_ne_one h.1.symm).elim
  · obtain ⟨-, rfl⟩ := h
    rw [relation_unique k l]

def skolemSymbols := ZFSet.range skolemSymbolCode.{u}

theorem skolemSymbols_mem (hκ : κ.IsInaccessible) : skolemSymbols ∈ V κ := by
  have small : #skolemLanguage.{u}.Symbols < κ := by
    let _ : ∀ n, Subsingleton (skolemLanguage.{u}.Relations n) :=
      fun _ => ⟨relation_unique⟩
    rw [Language.Symbols, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hκ.aleph0_lt.le (small_skolemLanguage hκ)
      ((Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans_lt hκ.aleph0_lt)
  apply range_mem hκ small
  rintro (⟨n, k⟩ | ⟨n, k⟩)
  · exact pair_mem hκ (nat_mem hκ 0) (pair_mem hκ (nat_mem hκ n) (syntax_in_V hκ k.down))
  · exact pair_mem hκ (nat_mem hκ 1) (nat_mem hκ n)

variable {a γ : Ordinal.{u}} {X : ZFSet.{u}} [skolemLanguage.{u}.Structure ↥X]
  (B : Bank skolemLanguage.{u} X (γ + 1).ToType)

/-- All subsets of the coded domain and its square are present. The full
ω-function space and a graph for each external sequence are present too. -/
theorem q_sequences (hκ : κ.IsInaccessible) (hγ : γ < κ.ord) (ha : a < κ.ord) :
    (∀ S ⊆ qDomain B a, S ∈ V κ) ∧
    (∀ R ⊆ (qDomain B a).prod (qDomain B a), R ∈ V κ) ∧
    ZFSet.funs (ω : Ordinal.{u}).toZFSet (qDomain B a) ∈ V κ ∧
    ∀ f : ℕ → ↥(qDomain B a), ∃ G ∈ V κ,
      G ∈ ZFSet.funs (ω : Ordinal.{u}).toZFSet (qDomain B a) ∧
      ∀ n : ℕ, ∀ y, ZFSet.pair (numeral n) y ∈ G ↔ (f n).val = y := by
  have hd := qDomain_mem B hκ hγ ha
  exact ⟨fun _ h => ZFSet.mem_vonNeumann_of_subset h hd,
    fun _ h => ZFSet.mem_vonNeumann_of_subset h (prod_mem hκ hd hd),
    funs_mem hκ (omega_mem hκ) hd, omega_assignment hκ hd⟩

/-- No graph of a function from ω to the coded domain can exhibit a descent
at every consecutive pair. Functionality forces one sequence of values. -/
theorem no_descending_graph {G : ZFSet.{u}}
    (hG : G ∈ ZFSet.funs (ω : Ordinal.{u}).toZFSet (qDomain B a)) :
    ¬ ∀ n : ℕ, ∃ x y, ZFSet.pair (numeral n) x ∈ G ∧ ZFSet.pair (numeral (n + 1)) y ∈ G ∧
        ZFSet.pair y x ∈ qRelation B a := by
  intro h
  have hg := ZFSet.mem_funs.mp hG
  have unique (n : ℕ) := hg.2 _ (numeral_mem_omega n)
  choose f hf using fun n => (unique n).exists
  have mem (n : ℕ) : f n ∈ qDomain B a := (ZFSet.pair_mem_prod.mp (hg.1 (hf n))).2
  apply (wellFounded_iff_isEmpty_descending_chain.mp (qRelation_wf B a)).false
  refine ⟨fun n => ⟨f n, mem n⟩, fun n => ?_⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := h n
  rw [(unique n).unique hx (hf n), (unique (n + 1)).unique hy (hf (n + 1))] at hxy
  exact hxy

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {κ : Cardinal.{u}} {W A D R T : ZFSet.{u}} {m k : ℕ}

variable {γ a : Ordinal.{u}} {X : ZFSet.{u}} [skolemLanguage.{u}.Structure ↥X]
  (B : Bank skolemLanguage.{u} X (γ+1).ToType)

def testRow (t : TestIndex γ) (p : Fin t.1 → a.ToType) : ZFSet.{u} :=
  row t.2.2.1 (B.instanceAt p ∘ t.2.2.2) default

/-- A test can have many placements. At a short length the domain
contains exactly the tests which admit a placement. -/
def links (a : Ordinal.{u}) :=
  ZFSet.sep (fun z => ∃ (t : TestIndex γ) (p : Fin t.1 → a.ToType),
    StrictMono p ∧ z = ZFSet.pair (testCode γ t) (testRow B t p))
    (ZFSet.prod (testUniverse γ) (Rows (B.hull a)))

theorem links_iff (c z : ZFSet.{u}) : ZFSet.pair c z ∈ links B a ↔
    ∃ (t : TestIndex γ) (p : Fin t.1 → a.ToType), StrictMono p ∧
      c = testCode γ t ∧ z = testRow B t p := by
  constructor
  · intro h
    obtain ⟨_,t,p,hp,he⟩ := ZFSet.mem_sep.mp h
    exact ⟨t,p,hp,ZFSet.pair_inj.mp he⟩
  · rintro ⟨t,p,hp,rfl,rfl⟩
    exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
      ⟨ZFSet.mem_range_self t, row_valid _ _ _⟩, t,p,hp,rfl⟩

theorem linked (t : TestIndex γ) (p : Fin t.1 → a.ToType) (hp : StrictMono p) :
    ZFSet.pair (testCode γ t) (testRow B t p) ∈ links B a :=
  (links_iff B _ _).mpr ⟨t,p,hp,rfl,rfl⟩

variable (hκ : κ.IsInaccessible) (hγ : γ < κ.ord) (ha : a < κ.ord)
include hκ hγ ha

theorem small_hull : B.hull a ∈ V κ :=
  B.hull_mem_vonNeumann hκ (parameter_card_lt hκ hγ) (small_skolemLanguage hκ) ha

theorem links_mem : links B a ∈ V κ :=
  ZFSet.mem_vonNeumann_of_subset ZFSet.sep_subset (prod_mem hκ (testUniverse_mem hκ hγ)
    (rows_mem hκ (small_hull B hκ hγ ha)))

theorem testRow_mem (t : TestIndex γ) (p : Fin t.1 → a.ToType) : testRow B t p ∈ V κ :=
  row_mem _ _ _ hκ (small_hull B hκ hγ ha)

theorem links_total (hl : ω ≤ a) (c : V κ) (hc : c.val ∈ testUniverse γ) :
    ∃ z : V κ, ZFSet.pair c.val z.val ∈ links B a := by
  obtain ⟨t, ht⟩ := ZFSet.mem_range.mp hc
  let p : Fin t.1 → a.ToType :=
    fun i => Ordinal.ToType.mk ⟨i.val, (Ordinal.natCast_lt_omega0 i.val).trans_le hl⟩
  have hp : StrictMono p := fun i j hij =>
    Ordinal.ToType.mk.strictMono (show (i.val : Ordinal.{u}) < (j.val : Ordinal.{u})
      from Nat.cast_lt.mpr hij)
  exact ⟨⟨_,testRow_mem B hκ hγ ha t p⟩, (links_iff B _ _).mpr ⟨t,p,hp,ht.symm,rfl⟩⟩

variable {s : skolemLanguage.{u}.Functions 2} (U : B.Unary A)
  (hs : Separates X s) (hwit : HasWitnesses skolemLanguage X A) (hp : U.predImage a = A)
include U hs hwit hp

/-- The truth set for the template agrees with the membership formula
evaluated on every admissible placement in this actual collapsed stage. -/
theorem test_satisfaction (hA : A ∈ V κ)
    (t : TestIndex γ) (p : Fin t.1 → a.ToType) (h : StrictMono p) :
    testCode γ t ∈ testTruth B A ↔
      @Formula.Realize language _ (structureOn ∅ (V κ)) _ (satFormula hκ)
        ![⟨_,small_hull B hκ hγ ha⟩, ⟨A,hA⟩, ⟨_,testRow_mem B hκ hγ ha t p⟩] := by
  obtain ⟨n,m,φ,ts⟩ := t
  have he := Bank.truth_iff U hs hwit φ ts p h
  rw [hp] at he
  exact ((testCode_mem_truth B A _).trans he).trans
    (satisfaction hκ (small_hull B hκ hγ ha) hA φ (B.instanceAt p ∘ ts) default).symm

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {κ : Cardinal.{u}} {W A D R T : ZFSet.{u}} {m k : ℕ}

/-- L relates each syntactic test to the rows of all its placements. -/
def Agreement (W D A L S : ZFSet.{u}) : Prop :=
  ∀ c z : W, ZFSet.pair c.val z.val ∈ L → (c.val ∈ S ↔ ValidAt W D A z.val tags)

def Coverage (W C L S : ZFSet.{u}) : Prop :=
  (∀ c : W, c.val ∈ S → c.val ∈ C) ∧
    ∀ c : W, c.val ∈ C → ∃ z : W, ZFSet.pair c.val z.val ∈ L

/-- The six inputs are the coded quotient, its relation, the collapsed
domain, its predicate, the placement relation and the proposed theory. -/
private theorem agree_def (hκ : κ.IsInaccessible) :
    DefP (fun v : Fin 6 → ↥(V κ) =>
      Agreement (V κ) (v 2).val (v 3).val (v 4).val (v 5).val) := by
  have p (i : Fin 6) := DefF.var (κ := κ) (I := Fin 6 ⊕ Fin 2) (.inl i)
  have c := DefF.var (κ := κ) (I := Fin 6 ⊕ Fin 2) (.inr 0)
  have z := DefF.var (κ := κ) (I := Fin 6 ⊕ Fin 2) (.inr 1)
  have judge := ((c.pair z hκ).mem (p 4)).imp
    ((c.mem (p 5)).iff (DefP.sat hκ (p 2) (p 3) z))
  apply judge.alls.congr
  intro v
  exact ⟨fun h c z => h ![c,z], fun h w => h (w 0) (w 1)⟩

private theorem cover_def (hκ : κ.IsInaccessible) :
    DefP (fun v : Fin 3 → ↥(V κ) => Coverage (V κ) (v 0).val (v 1).val (v 2).val) := by
  have p (i : Fin 3) := DefF.var (κ := κ) (I := Fin 3 ⊕ Fin 1) (.inl i)
  have c := DefF.var (κ := κ) (I := Fin 3 ⊕ Fin 1) (.inr 0)
  have z := DefF.var (κ := κ) (I := (Fin 3 ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have hz := ((c.lift.pair z hκ).mem (p 1).lift).ex
  exact ((c.mem (p 2)).imp (c.mem (p 0))).all.and ((c.mem (p 0)).imp hz).all

def checkFormula (hκ : κ.IsInaccessible) : language.Formula (Fin 6) :=
  wfFormula.relabel ![0,1] ⊓ (agree_def hκ).choose

def coverFormula (hκ : κ.IsInaccessible) : language.Formula (Fin 3) := (cover_def hκ).choose

theorem realize_check (hκ : κ.IsInaccessible) (q r d a l s : V κ) :
    @Formula.Realize language _ (structureOn ∅ (V κ)) _ (checkFormula hκ) ![q,r,d,a,l,s] ↔
    WellFounded (fun x y : ↥q.val => ZFSet.pair x.val y.val ∈ r.val) ∧
      Agreement (V κ) d.val a.val l.val s.val := by
  let := structureOn ∅ (V κ)
  rw [checkFormula, Formula.realize_inf, Formula.realize_relabel, (agree_def hκ).choose_spec]
  have he : ![q,r,d,a,l,s] ∘ (![0,1] : Fin 2 → Fin 6) = ![q,r] := by
    apply funext
    rw [Fin.forall_fin_two]
    exact ⟨rfl,rfl⟩
  rw [he]
  exact and_congr (realize_wf (V κ) (ZFSet.isTransitive_vonNeumann _) q r
    (fun _ h => ZFSet.mem_vonNeumann_of_subset h q.property)) Iff.rfl

theorem realize_cover (hκ : κ.IsInaccessible) (c l s : V κ) :
    @Formula.Realize language _ (structureOn ∅ (V κ)) _ (coverFormula hκ) ![c,l,s] ↔
      Coverage (V κ) c.val l.val s.val :=
  (cover_def hκ).choose_spec ![c,l,s]

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative

universe u
noncomputable section

variable {W : ZFSet.{u}}

namespace Decode

variable {I : Type}

private def mem (x y : I) : language.Formula I :=
  Relations.formula₂ (L := language) Rel.mem (.var x) (.var y)

private theorem read_mem (x y : I) (v : I → ↥W) :
    @Formula.Realize language _ (structureOn ∅ W) _ (mem x y) v ↔ (v x).val ∈ (v y).val := by
  let := structureOn ∅ W
  rw [mem, Formula.realize_rel₂]
  rfl

private def arc (g i j : I) : language.Formula I := edge.relabel ![g, i, j]

private theorem read_arc (ht : W.IsTransitive) (g i j : I) (v : I → ↥W) :
    @Formula.Realize language _ (structureOn ∅ W) _ (arc g i j) v ↔
      ZFSet.pair (v i).val (v j).val ∈ (v g).val := by
  have eq : v ∘ ![g, i, j] = ![v g, v i, v j] := by
    apply funext
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    exact ⟨rfl, rfl, rfl⟩
  let := structureOn ∅ W
  rw [arc, Formula.realize_relabel, eq, realize_edge W ht]

/-- Exclude every non-pair and every pair with coordinates outside the indicated sets. -/
private def typed (g d t : I) : language.Formula I :=
  let clause : language.Formula ((I ⊕ Fin 1) ⊕ Fin 4) :=
    mem (.inr 0) (.inl (.inl d)) ⊓ (mem (.inr 1) (.inl (.inl t)) ⊓
      (two (.inr 2) (.inr 0) (.inr 0) ⊓ (two (.inr 3) (.inr 0) (.inr 1) ⊓
        two (.inl (.inr 0)) (.inr 2) (.inr 3))))
  ((mem (.inr 0) (.inl g)).imp (clause.iExs (Fin 4))).iAlls (Fin 1)

private theorem read_typed (ht : W.IsTransitive) (g d t : I) (v : I → ↥W) :
    @Formula.Realize language _ (structureOn ∅ W) _ (typed g d t) v ↔
      (v g).val ⊆ ZFSet.prod (v d).val (v t).val := by
  simp only [typed, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iExs,
    Formula.realize_inf, read_mem, realize_two W ht, Sum.elim_inl, Sum.elim_inr,
    ZFSet.pair_eq_singleton]
  constructor
  · intro h z hz
    obtain ⟨w, hw, hw', hu, hu', he⟩ := h (fun _ => ⟨z, ht.mem_trans hz (v g).property⟩) hz
    refine ZFSet.mem_prod.mpr ⟨_, hw, _, hw', ?_⟩
    exact he.trans (by rw [hu, hu']; rfl)
  · intro h z hz
    obtain ⟨a, ha, b, hb, he⟩ := ZFSet.mem_prod.mp (h hz)
    have hp : ZFSet.pair a b ∈ W := he ▸ (z 0).property
    have hs : ({a} : ZFSet.{u}) ∈ W := ht.mem_trans (ZFSet.mem_pair.mpr (Or.inl rfl)) hp
    have hd : ({a,b} : ZFSet.{u}) ∈ W := ht.mem_trans (ZFSet.mem_pair.mpr (Or.inr rfl)) hp
    exact ⟨![⟨a, ht.mem_trans ha (v d).property⟩, ⟨b, ht.mem_trans hb (v t).property⟩,
      ⟨_, hs⟩, ⟨_, hd⟩], ha, hb, rfl, rfl, he⟩

private def transitive (t : I) : language.Formula I :=
  ((mem (.inr 0) (.inl t)).imp
    ((mem (.inr 1) (.inr 0)).imp (mem (.inr 1) (.inl t)))).iAlls (Fin 2)

private theorem read_transitive (ht : W.IsTransitive) (t : I) (v : I → ↥W) :
    @Formula.Realize language _ (structureOn ∅ W) _ (transitive t) v ↔
      (v t).val.IsTransitive := by
  simp only [transitive, Formula.realize_iAlls, Formula.realize_imp, read_mem,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h a ha b hb
    have ha' := ht.mem_trans ha (v t).property
    exact h ![⟨a, ha'⟩, ⟨b, ht.mem_trans hb ha'⟩] ha hb
  · exact fun h _ ha hb => h.mem_trans hb ha

private def total (d g : I) : language.Formula I :=
  ((mem (.inr 0) (.inl d)).imp
    ((arc (.inl (.inl g)) (.inl (.inr 0)) (.inr 0)).iExs (Fin 1))).iAlls (Fin 1)

private def onto (t g : I) : language.Formula I :=
  ((mem (.inr 0) (.inl t)).imp
    ((arc (.inl (.inl g)) (.inr 0) (.inl (.inr 0))).iExs (Fin 1))).iAlls (Fin 1)

private theorem read_total (ht : W.IsTransitive) (d g : I) (v : I → ↥W) :
    @Formula.Realize language _ (structureOn ∅ W) _ (total d g) v ↔
      ∀ i : W, i.val ∈ (v d).val → ∃ y : W, ZFSet.pair i.val y.val ∈ (v g).val := by
  simp only [total, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iExs,
    read_mem, read_arc ht, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h i hi
    obtain ⟨w, hw⟩ := h (fun _ => i) hi
    exact ⟨w 0, hw⟩
  · intro h i hi
    obtain ⟨y, hy⟩ := h (i 0) hi
    exact ⟨fun _ => y, hy⟩

private theorem read_onto (ht : W.IsTransitive) (t g : I) (v : I → ↥W) :
    @Formula.Realize language _ (structureOn ∅ W) _ (onto t g) v ↔
      ∀ y : W, y.val ∈ (v t).val → ∃ i : W, ZFSet.pair i.val y.val ∈ (v g).val := by
  simp only [onto, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iExs,
    read_mem, read_arc ht, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h y hy
    obtain ⟨w, hw⟩ := h (fun _ => y) hy
    exact ⟨w 0, hw⟩
  · intro h y hy
    obtain ⟨i, hi⟩ := h (y 0) hy
    exact ⟨fun _ => i, hi⟩

private def transport (g r : I) : language.Formula I :=
  let eq (i j : Fin 4) : language.Formula (I ⊕ Fin 4) :=
    (Term.var (.inr i)).equal (.var (.inr j))
  ((arc (.inl g) (.inr 0) (.inr 2)).imp ((arc (.inl g) (.inr 1) (.inr 3)).imp
    (((eq 0 1).iff (eq 2 3)) ⊓
      ((arc (.inl r) (.inr 0) (.inr 1)).iff (mem (.inr 2) (.inr 3)))))).iAlls (Fin 4)

private theorem read_transport (ht : W.IsTransitive) (g r : I) (v : I → ↥W) :
    @Formula.Realize language _ (structureOn ∅ W) _ (transport g r) v ↔
      ∀ i j y z : W, ZFSet.pair i.val y.val ∈ (v g).val → ZFSet.pair j.val z.val ∈ (v g).val →
        (i = j ↔ y = z) ∧ (ZFSet.pair i.val j.val ∈ (v r).val ↔ y.val ∈ z.val) := by
  simp only [transport, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iff,
    Formula.realize_inf, Formula.realize_equal, Term.realize_var, read_mem, read_arc ht,
    Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h i j y z => h ![i,j,y,z], fun h v => h (v 0) (v 1) (v 2) (v 3)⟩

end Decode

/-- The domain, relation, root index, transitive image, graph and root value.
Both sets of pairs are typed, and the graph is a bijective membership isomorphism. -/
structure Decoded (d r i t g x : W) : Prop where
  ordinal : d.val.IsOrdinal
  relation : r.val ⊆ d.val.prod d.val
  transitive : t.val.IsTransitive
  graph : g.val ⊆ d.val.prod t.val
  total : ∀ j : W, j.val ∈ d.val → ∃ y : W, ZFSet.pair j.val y.val ∈ g.val
  onto : ∀ y : W, y.val ∈ t.val → ∃ j : W, ZFSet.pair j.val y.val ∈ g.val
  iso : ∀ j k y z : W, ZFSet.pair j.val y.val ∈ g.val → ZFSet.pair k.val z.val ∈ g.val →
    (j = k ↔ y = z) ∧ (ZFSet.pair j.val k.val ∈ r.val ↔ y.val ∈ z.val)
  root : ZFSet.pair i.val x.val ∈ g.val

/-- The six arguments are ordered as in Decoded. The only relation symbol is membership. -/
def decodeFormula : language.Formula (Fin 6) :=
  ordinalFormula.relabel (fun _ => 0) ⊓
    (Decode.typed 1 0 0 ⊓ (Decode.transitive 3 ⊓ (Decode.typed 4 0 3 ⊓
    (Decode.total 0 4 ⊓ (Decode.onto 3 4 ⊓ (Decode.transport 4 1 ⊓ Decode.arc 4 2 5))))))

theorem realize_decode (ht : W.IsTransitive) (d r i t g x : W) :
    @Formula.Realize language _ (structureOn ∅ W) _ decodeFormula ![d,r,i,t,g,x] ↔
      Decoded d r i t g x := by
  let := structureOn ∅ W
  have ho : ![d,r,i,t,g,x] ∘ (fun _ : Fin 1 => (0 : Fin 6)) = Fin.cons d Fin.elim0 := by
    funext j
    rw [Fin.eq_zero j]
    rfl
  simp only [decodeFormula, Formula.realize_inf, Formula.realize_relabel, ho,
    realize_ordinalFormula ∅ W ht, Decode.read_typed ht, Decode.read_transitive ht,
    Decode.read_total ht, Decode.read_onto ht, Decode.read_transport ht, Decode.read_arc ht]
  constructor
  · rintro ⟨a,b,c,e,f,h,j,k⟩
    exact ⟨a,b,c,e,f,h,j,k⟩
  · exact fun h => ⟨h.ordinal, h.relation, h.transitive, h.graph, h.total, h.onto, h.iso, h.root⟩

/-- The transport clauses do not require an ordinal domain. They apply
both to presentations of arbitrary sets and to the term quotient. -/
structure Transports (d r t g : W) : Prop where
  transitive : t.val.IsTransitive
  graph : g.val ⊆ d.val.prod t.val
  total : ∀ j : W, j.val ∈ d.val → ∃ y : W, ZFSet.pair j.val y.val ∈ g.val
  onto : ∀ y : W, y.val ∈ t.val → ∃ j : W, ZFSet.pair j.val y.val ∈ g.val
  iso : ∀ j k y z : W, ZFSet.pair j.val y.val ∈ g.val → ZFSet.pair k.val z.val ∈ g.val →
    (j = k ↔ y = z) ∧ (ZFSet.pair j.val k.val ∈ r.val ↔ y.val ∈ z.val)

theorem Transports.forced {d r t g t' g' : W}
    (ht : W.IsTransitive) (h : Transports d r t g) (h' : Transports d r t' g')
    (x x' i : W) (hx : ZFSet.pair i.val x.val ∈ g.val)
    (hx' : ZFSet.pair i.val x'.val ∈ g'.val) : x = x' := by
  have wf : WellFounded (fun p q : W => p.val ∈ q.val) :=
    InvImage.wf (fun p : W => p.val) ZFSet.mem_wf
  have step (a : W) : ∀ b j : W, ZFSet.pair j.val a.val ∈ g.val →
      ZFSet.pair j.val b.val ∈ g'.val → a = b := by
    induction a using wf.induction with
    | h a ih =>
      intro b j hja hjb
      have ha := (ZFSet.pair_mem_prod.mp (h.graph hja)).2
      have hb := (ZFSet.pair_mem_prod.mp (h'.graph hjb)).2
      apply Subtype.ext
      apply ZFSet.ext
      intro z
      constructor
      · intro hz
        have hz' := h.transitive.mem_trans hz ha
        let p : W := ⟨z, ht.mem_trans hz a.property⟩
        obtain ⟨k, hp⟩ := h.onto p hz'
        obtain ⟨q, hq⟩ := h'.total k (ZFSet.pair_mem_prod.mp (h.graph hp)).1
        have hr := (h.iso k j p a hp hja).2.mpr hz
        have hqb := (h'.iso k j q b hq hjb).2.mp hr
        have he := ih p hz q k hp hq
        exact (show p.val ∈ b.val from he.symm ▸ hqb)
      · intro hz
        have hz' := h'.transitive.mem_trans hz hb
        let q : W := ⟨z, ht.mem_trans hz b.property⟩
        obtain ⟨k, hq⟩ := h'.onto q hz'
        obtain ⟨p, hp⟩ := h.total k (ZFSet.pair_mem_prod.mp (h'.graph hq)).1
        have hr := (h'.iso k j q b hq hjb).2.mpr hz
        have hpa := (h.iso k j p a hp hja).2.mp hr
        have he := ih p hpa q k hp hq
        exact (show q.val ∈ a.val from he ▸ hpa)
  exact step x x' i hx hx'

theorem Transports.subsets {d r t g t' g' : W}
    (ht : W.IsTransitive) (h : Transports d r t g) (h' : Transports d r t' g') :
    g.val ⊆ g'.val ∧ t.val ⊆ t'.val := by
  have sub : g.val ⊆ g'.val := by
    intro z hz
    obtain ⟨i,hi,y,hy,rfl⟩ := ZFSet.mem_prod.mp (h.graph hz)
    let j : W := ⟨i,ht.mem_trans hi d.property⟩
    let x : W := ⟨y,ht.mem_trans hy t.property⟩
    obtain ⟨b,hb⟩ := h'.total j hi
    have e := Transports.forced ht h h' x b j hz hb
    rwa [← e] at hb
  refine ⟨sub,?_⟩
  intro y hy
  obtain ⟨i,hi⟩ := h.onto ⟨y,ht.mem_trans hy t.property⟩ hy
  exact (ZFSet.pair_mem_prod.mp (h'.graph (sub hi))).2

/-- Comparing two proposed collapses by membership induction on the first image
forces the image at every common argument, including the distinguished root. -/
theorem Decoded.unique {d r i t g x t' g' x' : W}
    (ht : W.IsTransitive) (h : Decoded d r i t g x) (h' : Decoded d r i t' g' x') : x = x' := by
  have f : Transports d r t g := ⟨h.transitive,h.graph,h.total,h.onto,h.iso⟩
  have f' : Transports d r t' g' := ⟨h'.transitive,h'.graph,h'.total,h'.onto,h'.iso⟩
  exact Transports.forced ht f f' x x' i h.root h'.root

/-- With only the domain, relation, root index and proposed root value free,
quantify the transitive image and its isomorphism graph inside the universe. -/
def rootFormula : language.Formula (Fin 4) :=
  wfFormula.relabel ![0,1] ⊓
    (decodeFormula.relabel ![.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3]).iExs (Fin 2)

theorem realize_root (ht : W.IsTransitive) (d r i x : W) :
    @Formula.Realize language _ (structureOn ∅ W) _ rootFormula ![d,r,i,x] ↔
      @Formula.Realize language _ (structureOn ∅ W) _ wfFormula ![d,r] ∧
      ∃ t g : W, Decoded d r i t g x := by
  let := structureOn ∅ W
  have hw : ![d,r,i,x] ∘ ![(0 : Fin 4),1] = ![d,r] := by
    apply funext
    rw [Fin.forall_fin_two]
    exact ⟨rfl, rfl⟩
  have hd (w : Fin 2 → ↥W) :
      Sum.elim ![d,r,i,x] w ∘ ![.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3] =
        ![d,r,i,w 0,w 1,x] := by
    apply funext
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [rootFormula, Formula.realize_inf, Formula.realize_iExs, Formula.realize_relabel,
    hw, hd, realize_decode ht]
  refine and_congr_right fun _ => ?_
  exact ⟨fun ⟨w, h⟩ => ⟨w 0, w 1, h⟩, fun ⟨t, g, h⟩ => ⟨![t,g], h⟩⟩

theorem root_unique (ht : W.IsTransitive) {d r i x y : W}
    (hx : @Formula.Realize language _ (structureOn ∅ W) _ rootFormula ![d,r,i,x])
    (hy : @Formula.Realize language _ (structureOn ∅ W) _ rootFormula ![d,r,i,y]) : x = y := by
  obtain ⟨-, _, _, h⟩ := (realize_root ht d r i x).mp hx
  obtain ⟨-, _, _, h'⟩ := (realize_root ht d r i y).mp hy
  exact Decoded.unique ht h h'

variable {κ : Cardinal.{u}} {γ : Ordinal.{u}} {T x : ZFSet.{u}}

/-- The exact relation on the ordinal, represented by Kuratowski pairs. -/
def ordRelation (D : γ.ToType → γ.ToType → Prop) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ i j : γ.ToType,
    z = ZFSet.pair (i : Ordinal).toZFSet (j : Ordinal).toZFSet ∧ D i j)
    (γ.toZFSet.prod γ.toZFSet)

theorem pair_mem_ordRelation (D : γ.ToType → γ.ToType → Prop) (i j : γ.ToType) :
    ZFSet.pair (i : Ordinal).toZFSet (j : Ordinal).toZFSet ∈ ordRelation D ↔ D i j := by
  rw [ordRelation, ZFSet.mem_sep]
  constructor
  · rintro ⟨-, p, q, hpq, h⟩
    obtain ⟨hip, hjq⟩ := ZFSet.pair_inj.mp hpq
    rwa [ord_domain_injective γ hip, ord_domain_injective γ hjq]
  · intro h
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr i.toOrd.property,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr j.toOrd.property⟩, i, j, rfl, h⟩

theorem ordRelation_subset (D : γ.ToType → γ.ToType → Prop) :
    ordRelation D ⊆ γ.toZFSet.prod γ.toZFSet := ZFSet.sep_subset

theorem ordRelation_mem (hκ : κ.IsInaccessible) (hγ : γ < κ.ord)
    (D : γ.ToType → γ.ToType → Prop) : ordRelation D ∈ V κ :=
  ZFSet.mem_vonNeumann_of_subset ZFSet.sep_subset (prod_mem hκ (ord_mem hγ) (ord_mem hγ))

variable (e : γ.ToType ≃ ↥T) (D : γ.ToType → γ.ToType → Prop)
  (he : ∀ i j, D i j ↔ (e i).val ∈ (e j).val)

include e he in
theorem ordRelation_wf :
    WellFounded (fun i j : γ.toZFSet => ZFSet.pair i.val j.val ∈ ordRelation D) := by
  have get (x : γ.toZFSet) : ∃ i : γ.ToType, (i : Ordinal).toZFSet = x.val :=
    ZFSet.mem_range.mp (show x.val ∈ ZFSet.range (fun i : γ.ToType => (i : Ordinal).toZFSet)
      by rw [ord_domain]; exact x.property)
  choose index hi using get
  apply (InvImage.wf (fun i : γ.toZFSet => (e (index i)).val) ZFSet.mem_wf).mono
  intro i j h
  rw [← hi i, ← hi j, pair_mem_ordRelation] at h
  exact (he _ _).mp h

include e he in
theorem ordRelation_realize (hκ : κ.IsInaccessible) (hγ : γ < κ.ord) :
    @Formula.Realize language _ (structureOn ∅ (V κ)) _ wfFormula
      ![⟨γ.toZFSet, ord_mem hγ⟩, ⟨ordRelation D, ordRelation_mem hκ hγ D⟩] := by
  apply (realize_wf _ (ZFSet.isTransitive_vonNeumann _) _ _
    (fun _ h => ZFSet.mem_vonNeumann_of_subset h (ord_mem hγ))).mpr
  exact ordRelation_wf e D he


/-- The actual graph of the enumeration, as a function on the ordinal. -/
def ordIsoGraph : ZFSet.{u} := ordGraph (fun i => (e i).val)

theorem ordIsoGraph_isFunc : ZFSet.IsFunc γ.toZFSet T (ordIsoGraph e) :=
  ordGraph_isFunc (fun i => (e i).property)

theorem ordIsoGraph_mem (hκ : κ.IsInaccessible) (hγ : γ < κ.ord) (hT : T ∈ V κ) :
    ordIsoGraph e ∈ V κ :=
  ordGraph_mem hκ hγ hT (fun i => (e i).property)

theorem position_mem (hγ : γ < κ.ord) (r : γ.ToType) : (r : Ordinal).toZFSet ∈ V κ :=
  ord_mem (lt_trans r.toOrd.property hγ)

include he in
theorem ordinal_decoded (hκ : κ.IsInaccessible) (hγ : γ < κ.ord)
    (hT : T ∈ V κ) (ht : T.IsTransitive) (r : γ.ToType) (hx : x ∈ T) (hr : (e r).val = x) :
    Decoded (W := V κ) ⟨γ.toZFSet, ord_mem hγ⟩ ⟨ordRelation D, ordRelation_mem hκ hγ D⟩
      ⟨(r : Ordinal).toZFSet, position_mem hγ r⟩ ⟨T, hT⟩
      ⟨ordIsoGraph e, ordIsoGraph_mem e hκ hγ hT⟩
      ⟨x, (ZFSet.isTransitive_vonNeumann _).mem_trans hx hT⟩ := by
  have hv := ZFSet.isTransitive_vonNeumann κ.ord
  have read (i : γ.ToType) :
      ZFSet.pair (i : Ordinal).toZFSet (e i).val ∈ ordIsoGraph e :=
    pair_mem_graph.mpr ⟨i, rfl, rfl⟩
  refine ⟨ZFSet.isOrdinal_toZFSet γ, ordRelation_subset D, ht, (ordIsoGraph_isFunc e).1,
    ?_, ?_, ?_, pair_mem_graph.mpr ⟨r, rfl, hr⟩⟩
  · intro j hj
    change j.val ∈ γ.toZFSet at hj
    rw [← ord_domain] at hj
    obtain ⟨i, hi⟩ := ZFSet.mem_range.mp hj
    exact ⟨⟨(e i).val, hv.mem_trans (e i).property hT⟩, hi ▸ read i⟩
  · intro y hy
    obtain ⟨i, hi⟩ := e.surjective ⟨y.val, hy⟩
    exact ⟨⟨_, position_mem hγ i⟩, pair_mem_graph.mpr ⟨i, rfl, congrArg Subtype.val hi⟩⟩
  · intro j k y z hj hk
    obtain ⟨p, hp, hp'⟩ := pair_mem_graph.mp hj
    obtain ⟨q, hq, hq'⟩ := pair_mem_graph.mp hk
    change (j = k ↔ y = z) ∧ (ZFSet.pair j.val k.val ∈ ordRelation D ↔ y.val ∈ z.val)
    rw [Subtype.ext_iff, Subtype.ext_iff, ← hp, ← hq, ← hp', ← hq', pair_mem_ordRelation, he]
    exact ⟨(ord_domain_injective γ).eq_iff.trans (e.injective.eq_iff.symm.trans Subtype.ext_iff),
      Iff.rfl⟩

include he in
/-- The literal relation and the given enumeration satisfy the internal
well-foundedness and collapse tests. Even after existentially quantifying the
image and graph, just the intended set satisfies the root test. -/
theorem ordinal_decode (hκ : κ.IsInaccessible) (hγ : γ < κ.ord)
    (hT : T ∈ V κ) (ht : T.IsTransitive) (r : γ.ToType) (hx : x ∈ T) (hr : (e r).val = x) :
    let d : V κ := ⟨γ.toZFSet, ord_mem hγ⟩
    let rel : V κ := ⟨ordRelation D, ordRelation_mem hκ hγ D⟩
    let i : V κ := ⟨(r : Ordinal).toZFSet, position_mem hγ r⟩
    let g : V κ := ⟨ordIsoGraph e, ordIsoGraph_mem e hκ hγ hT⟩
    let z : V κ := ⟨x, (ZFSet.isTransitive_vonNeumann _).mem_trans hx hT⟩
    @Formula.Realize language _ (structureOn ∅ (V κ)) _ wfFormula ![d,rel] ∧
    @Formula.Realize language _ (structureOn ∅ (V κ)) _ decodeFormula
      ![d,rel,i,⟨T,hT⟩,g,z] ∧
    ∀ y : V κ, @Formula.Realize language _ (structureOn ∅ (V κ)) _ rootFormula
      ![d,rel,i,y] ↔ y.val = x := by
  intro d rel i g z
  let := structureOn ∅ (V κ)
  have hv := ZFSet.isTransitive_vonNeumann κ.ord
  have hw := ordRelation_realize e D he hκ hγ
  have hd := ordinal_decoded e D he hκ hγ hT ht r hx hr
  have hz := (realize_root hv d rel i z).mpr ⟨hw, ⟨T,hT⟩, g, hd⟩
  refine ⟨hw, (realize_decode hv d rel i ⟨T,hT⟩ g z).mpr hd, fun y => ?_⟩
  exact ⟨fun hy => congrArg Subtype.val (root_unique hv hy hz),
    fun hy => (show y = z from Subtype.ext hy).symm ▸ hz⟩

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative

universe u
noncomputable section

variable {κ : Cardinal.{u}} {γ : Ordinal.{u}} {T x : ZFSet.{u}} {m : ℕ}
  (e : γ.ToType ≃ ↥T) (D : γ.ToType → γ.ToType → Prop)
  (he : ∀ i j, D i j ↔ (e i).val ∈ (e j).val) (r : γ.ToType) (hr : (e r).val = x)

/-- On the ordinal presentation, the predicate is the set of predecessors of r. -/
@[instance_reducible] def ordinalStructure : language.Structure γ.ToType where
  funMap := fun {_} f => nomatch f
  RelMap := fun {_} R v => match R with
    | Rel.mem => D (v 0) (v 1)
    | Rel.pred => D (v 0) r

/-- The given enumeration is an isomorphism for both relation symbols. -/
def parameterEquiv (he : ∀ i j, D i j ↔ (e i).val ∈ (e j).val)
    (r : γ.ToType) (hr : (e r).val = x) :
    @Language.Equiv language γ.ToType ↥T (ordinalStructure D r) (structureOn x T) := by
  let := ordinalStructure D r
  let := structureOn x T
  refine ⟨e, (fun {_} f => nomatch f), ?_⟩
  intro n R v
  cases R with
  | mem => exact (he (v 0) (v 1)).symm
  | pred =>
    change (e (v 0)).val ∈ x ↔ D (v 0) r
    rw [← hr, he]

include he hr in
theorem parameter_transfer (φ : language.Formula (Fin m)) (j : Fin m → γ.ToType) :
    @Formula.Realize language _ (structureOn x T) _ φ (e ∘ j) ↔
      @Formula.Realize language _ (ordinalStructure D r) _ φ j := by
  let := ordinalStructure D r
  let := structureOn x T
  exact StrongHomClass.realize_formula (parameterEquiv e D he r hr) φ (v := j)

include he in
/-- Both the index tuple and its image are set functions. All coordinates use
the same ordinal relation, transitive target and enumeration graph. -/
theorem parameter_decode (hκ : κ.IsInaccessible) (hγ : γ < κ.ord)
    (hT : T ∈ V κ) (ht : T.IsTransitive) (j : Fin m → γ.ToType) :
    let d : V κ := ⟨γ.toZFSet, ord_mem hγ⟩
    let rel : V κ := ⟨ordRelation D, ordRelation_mem hκ hγ D⟩
    let g : V κ := ⟨ordIsoGraph e, ordIsoGraph_mem e hκ hγ hT⟩
    let p : Fin m → ↥(V κ) := fun i => ⟨(j i : Ordinal).toZFSet, position_mem hγ (j i)⟩
    let q : Fin m → ↥(V κ) := fun i =>
      ⟨(e (j i)).val, (ZFSet.isTransitive_vonNeumann _).mem_trans (e (j i)).property hT⟩
    ∃ I ∈ V κ, ∃ F ∈ V κ, I ∈ ZFSet.funs (m : Ordinal).toZFSet γ.toZFSet ∧
      F ∈ ZFSet.funs (m : Ordinal).toZFSet T ∧
      ∀ i : Fin m,
        (∀ z, ZFSet.pair (i.val : Ordinal).toZFSet z ∈ I ↔ (p i).val = z) ∧
        (∀ z, ZFSet.pair (i.val : Ordinal).toZFSet z ∈ F ↔ (q i).val = z) ∧
        @Formula.Realize language _ (structureOn ∅ (V κ)) _ decodeFormula
          ![d,rel,p i,⟨T,hT⟩,g,q i] ∧
        (∀ y : V κ, @Formula.Realize language _ (structureOn ∅ (V κ)) _ rootFormula
          ![d,rel,p i,y] ↔ y.val = (e (j i)).val) := by
  intro d rel g p q
  let idx : Fin m → ↥γ.toZFSet := fun i =>
    ⟨(j i : Ordinal).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr (j i).toOrd.property⟩
  obtain ⟨I, hI, hIf, hIr⟩ := fin_assignment hκ (ord_mem hγ) idx
  obtain ⟨F, hF, hFf, hFr⟩ := fin_assignment hκ hT (e ∘ j)
  refine ⟨I, hI, F, hF, hIf, hFf, fun i => ⟨hIr i, hFr i, ?_⟩⟩
  exact (ordinal_decode e D he hκ hγ hT ht (j i) (e (j i)).property rfl).2

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {κ : Cardinal.{u}} {a γ : Ordinal.{u}} {X A : ZFSet.{u}} {n : ℕ}

/-- The arity is part of the code since syntax trees can ignore variables. -/
def symbolCode (k : Σ n, skolemLanguage.{u}.Functions n) : ZFSet.{u} :=
  ZFSet.pair (numeral k.1) (syntaxCode k.2.down)

theorem symbolCode_injective : Function.Injective symbolCode.{u} := by
  rintro ⟨n, k⟩ ⟨m, l⟩ e
  obtain ⟨hn, h⟩ := ZFSet.pair_inj.mp e
  obtain rfl := numeral_injective hn
  have eq : k = l := ULift.down_injective (syntaxCode_injective h)
  rw [eq]

variable (F : Selectors A X)

/-- Fix one defining graph formula for each function symbol. -/
def graphFormula (φ : language.Formula (Fin (n+1))) : language.Formula (Fin (n+1)) :=
  (F.graph φ).choose

def selectorGraph : ZFSet.{u} :=
  graph symbolCode (fun k => syntaxCode (graphFormula F k.2.down))

theorem selectorGraph_isFunc :
    ZFSet.IsFunc (ZFSet.range symbolCode.{u}) (ZFSet.vonNeumann (ω : Ordinal.{u})) (selectorGraph F) :=
  graph_isFunc symbolCode_injective (fun k => syntaxCode_mem (graphFormula F k.2.down))

theorem selectorGraph_mem (hκ : κ.IsInaccessible) : selectorGraph F ∈ V κ :=
  graph_mem hκ (small_skolemLanguage hκ)
    (fun k => pair_mem hκ (nat_mem hκ _) (syntax_in_V hκ k.2.down))
    (fun k => syntax_in_V hκ (graphFormula F k.2.down))

theorem pair_mem_selectorGraph (φ : language.Formula (Fin (n+1))) (z : ZFSet.{u}) :
    ZFSet.pair (ZFSet.pair (numeral n) (syntaxCode φ)) z ∈ selectorGraph F ↔
      syntaxCode (graphFormula F φ) = z :=
  graph_read symbolCode_injective (fun k => syntaxCode (graphFormula F k.2.down)) ⟨n, ⟨φ⟩⟩ z

theorem selectorGraph_read (φ ψ : language.Formula (Fin (n+1))) :
    ZFSet.pair (ZFSet.pair (numeral n) (syntaxCode φ)) (syntaxCode ψ) ∈ selectorGraph F ↔
      graphFormula F φ = ψ :=
  (pair_mem_selectorGraph F φ _).trans (Function.Injective.eq_iff syntaxCode_injective)

/-- The output term and all arguments are placed together. The graph formula
on the collapsed hull thus tests precisely the collapsed function term. -/
theorem hull_function (φ : language.Formula (Fin (n+1))) :
    letI := F.interpret
    ∀ (B : Bank skolemLanguage.{u} X (γ + 1).ToType) (U : B.Unary A)
      {s : skolemLanguage.{u}.Functions 2}, Separates X s → HasWitnesses skolemLanguage X A →
      U.predImage a = A →
      ∀ (t : Fin n → Terms skolemLanguage.{u} (γ + 1).ToType a) (y : B.hull a),
        @Formula.Realize language _ (structureOn A (B.hull a)) _ (graphFormula F φ)
          (Fin.cons y (B.atHull ∘ t)) ↔ y = B.atHull (.func ⟨φ⟩ t) := by
  let := F.interpret
  intro B U s hs hwit hA t y
  obtain ⟨r, rfl⟩ := B.atHull_surjective a y
  let z : Terms skolemLanguage.{u} (γ + 1).ToType a := .func ⟨φ⟩ t
  let v : Fin (n+1) → Terms skolemLanguage.{u} (γ + 1).ToType a := Fin.cons r t
  let Q := r.varFinsetLeft ∪ z.varFinsetLeft
  let S := Q ∪ Finset.univ.biUnion (fun i => (v i).varFinsetLeft)
  let f := place.{u,u} (a := a) (S : Set a.ToType) S.finite_toSet.countable
  have hf : StrictMonoOn f (S : Set a.ToType) := place_strict (a := a) (S : Set a.ToType) S.finite_toSet.countable
  have hfq : StrictMonoOn f (Q : Set a.ToType) :=
    fun _ hx _ hy h => hf (Finset.mem_union_left _ hx) (Finset.mem_union_left _ hy) h
  have hv (i : Fin (n+1)) : (v i).varFinsetLeft ⊆ S :=
    Finset.Subset.trans (Finset.subset_biUnion_of_mem
      (fun j => (v j).varFinsetLeft) (Finset.mem_univ i)) Finset.subset_union_right
  have ht := Bank.transfer_formula U hs hwit (graphFormula F φ) v hv f hf
  unfold v at ht
  rw [hA, Fin.comp_cons, Fin.comp_cons] at ht
  have h := (B.independent r z f (Bank.pairPlacement r z) hfq
    (place_strict (a := a) (Q : Set a.ToType) Q.finite_toSet.countable)).1
  refine ht.trans (((F.graph φ).choose_spec (B.eval f ∘ t) (B.eval f r)).trans ?_)
  change B.eval f r = B.eval f z ↔ B.atHull r = B.atHull z
  refine h.trans ((B.eq_iff r z).symm.trans ?_)
  rw [Subtype.ext_iff]
  exact (B.collapse_injective hs).eq_iff.symm

/-- Evaluation of each Skolem symbol through the same internal satisfaction formula. -/
theorem satisfaction_function (hκ : κ.IsInaccessible) (hγ : γ < κ.ord) (ha : a < κ.ord)
    (hA : A ∈ V κ) (φ : language.Formula (Fin (n+1))) :
    letI := F.interpret
    ∀ (B : Bank skolemLanguage.{u} X (γ + 1).ToType) (U : B.Unary A)
      {s : skolemLanguage.{u}.Functions 2}, Separates X s → HasWitnesses skolemLanguage X A →
      U.predImage a = A →
      ∀ (t : Fin n → Terms skolemLanguage.{u} (γ + 1).ToType a) (y : B.hull a),
        let hd := B.hull_mem_vonNeumann hκ (parameter_card_lt hκ hγ) (small_skolemLanguage hκ) ha
        let v := Fin.cons (α := fun _ => ↥(B.hull a)) y (B.atHull ∘ t)
        let ψ := graphFormula F φ
        @Formula.Realize language _ (structureOn ∅ (V κ)) _ (satFormula hκ)
          ![⟨B.hull a,hd⟩, ⟨A,hA⟩, ⟨row ψ v default, row_mem ψ v default hκ hd⟩] ↔
          y = B.atHull (.func ⟨φ⟩ t) := by
  let := F.interpret
  intro B U s hs hwit hpred t y hd v ψ
  exact (satisfaction hκ hd hA ψ v default).trans (hull_function F φ B U hs hwit hpred t y)

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {κ : Cardinal.{u}} {W A D R T : ZFSet.{u}} {m k : ℕ}

variable {γ a : Ordinal.{u}} {X : ZFSet.{u}} [skolemLanguage.{u}.Structure ↥X]
  (B : Bank skolemLanguage.{u} X (γ+1).ToType) (hκ : κ.IsInaccessible)
  (hγ : γ < κ.ord) (ha : a < κ.ord) (hA : A ∈ V κ)
  {s : skolemLanguage.{u}.Functions 2} (U : B.Unary A)
  (hs : Separates X s) (hwit : HasWitnesses skolemLanguage X A) (hp : U.predImage a = A)

include hκ hγ ha hA U hs hwit hp

theorem template_agrees :
    Agreement (V κ) (B.hull a) A (links B a) (testTruth B A) := by
  intro c z hz
  obtain ⟨t,p,h,ec,ez⟩ := (links_iff B _ _).mp hz
  rw [ec,ez]
  exact (test_satisfaction B hκ hγ ha U hs hwit hp hA t p h).trans
    (realize_sat hκ _ _ _)

theorem internal_check :
    @Formula.Realize language _ (structureOn ∅ (V κ)) _ (checkFormula hκ)
      ![⟨_, qDomain_mem B hκ hγ ha⟩, ⟨_, qRelation_mem B hκ hγ ha⟩,
        ⟨_, small_hull B hκ hγ ha⟩, ⟨A,hA⟩, ⟨_, links_mem B hκ hγ ha⟩,
        ⟨_, testTruth_mem B A hκ hγ⟩] :=
  (realize_check hκ _ _ _ _ _ _).mpr
    ⟨qRelation_wf B a, template_agrees B hκ hγ ha hA U hs hwit hp⟩

/-- At any length admitting all finite tuples, the two membership
formulas determine exactly one subset of the whole test universe. -/
theorem unique_theory (hl : ω ≤ a) (S : V κ) :
    (@Formula.Realize language _ (structureOn ∅ (V κ)) _ (checkFormula hκ)
      ![⟨_, qDomain_mem B hκ hγ ha⟩, ⟨_, qRelation_mem B hκ hγ ha⟩,
        ⟨_, small_hull B hκ hγ ha⟩, ⟨A,hA⟩, ⟨_, links_mem B hκ hγ ha⟩, S] ∧
    @Formula.Realize language _ (structureOn ∅ (V κ)) _ (coverFormula hκ)
      ![⟨_, testUniverse_mem hκ hγ⟩, ⟨_, links_mem B hκ hγ ha⟩, S]) ↔
      S.val = testTruth B A := by
  rw [realize_check, realize_cover]
  have correct := template_agrees B hκ hγ ha hA U hs hwit hp
  have total := links_total B hκ hγ ha hl
  have sub : testTruth B A ⊆ testUniverse γ := ZFSet.sep_subset
  constructor
  · rintro ⟨⟨_,agree⟩,small,_⟩
    apply ZFSet.ext
    intro c
    have ht := ZFSet.isTransitive_vonNeumann κ.ord
    constructor
    · intro hc
      let x : V κ := ⟨c,ht.mem_trans hc S.property⟩
      obtain ⟨z,hz⟩ := total x (small x hc)
      exact (correct x z hz).mpr ((agree x z hz).mp hc)
    · intro hc
      let x : V κ := ⟨c,ht.mem_trans hc (testTruth_mem B A hκ hγ)⟩
      obtain ⟨z,hz⟩ := total x (sub hc)
      exact (agree x z hz).mpr ((correct x z hz).mp hc)
  · intro he
    rw [he]
    exact ⟨⟨qRelation_wf B a,correct⟩, fun _ h => sub h, total⟩

end
end IU.CardinalFoundation.Inside


namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {A : ZFSet.{u}}
  {κ : Cardinal.{u}} {γ a b : Ordinal.{u}} [skolemLanguage.{u}.Structure ↥(level A κ.ord)]
  {E : SourceExpansion skolemLanguage.{u} (level A κ.ord) A level}
  (B : Bank skolemLanguage.{u} (level A κ.ord) (γ + 1).ToType)
  {U : B.Unary A} (laws : HullConclusions E B U)
  (H : LevelObservation level) (hκ : κ.IsInaccessible) (hγ : γ < κ.ord)

/-- The actual levels preceding the rank of the collapsed hull. -/
def hullStages (a : Ordinal.{u}) : ZFSet.{u} :=
  ordGraph (fun i : (B.hull a).rank.ToType => level A (i : Ordinal))

theorem pair_mem_hullStages (hb : b < (B.hull a).rank) (y : ZFSet.{u}) :
    ZFSet.pair b.toZFSet y ∈ hullStages B a ↔ level A b = y := by
  simpa only [hullStages, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply] using
    pair_mem_ordGraph (fun i : (B.hull a).rank.ToType => level A (i : Ordinal))
      (Ordinal.ToType.mk ⟨b, hb⟩) y

include laws H in
theorem hullStages_isFunc (a : Ordinal.{u}) :
    ZFSet.IsFunc (B.hull a).rank.toZFSet (B.hull a) (hullStages B a) := by
  have eq := laws.2.2.2.1 a
  have er := (congrArg ZFSet.rank eq).trans (H.rank_eq A _)
  have hh : B.hull a = level A (B.hull a).rank := eq.trans (congrArg (level A) er.symm)
  apply ordGraph_isFunc
  intro i
  have hi := H.mem_of_lt A (Set.mem_Iio.mp i.toOrd.property)
  rw [← hh] at hi
  exact hi

include laws H hκ in
theorem hullStages_mem (ha : a < κ.ord) : hullStages B a ∈ V κ := by
  have hh := (laws.2.2.2.2.1 a ha).1
  exact (ZFSet.isTransitive_vonNeumann _).mem_trans
    (ZFSet.mem_funs.mpr (hullStages_isFunc B laws H a))
    (funs_mem hκ (ord_mem (ZFSet.mem_vonNeumann.mp hh)) hh)

section Transition
variable (E)

/-- The graph on the member subtypes of the two original transitive hulls. -/
def transitionGraph (e : a.ToType ↪o b.ToType) : ZFSet.{u} :=
  graph (fun x : B.hull a => x.val) (fun x => (B.hullMap E.sep_ok e x).val)

theorem pair_mem_transitionGraph (e : a.ToType ↪o b.ToType) (x : B.hull a) (y : ZFSet.{u}) :
    ZFSet.pair x.val y ∈ transitionGraph E B e ↔ (B.hullMap E.sep_ok e x).val = y :=
  graph_read Subtype.val_injective _ x y

theorem transitionGraph_isFunc (e : a.ToType ↪o b.ToType) :
    ZFSet.IsFunc (B.hull a) (B.hull b) (transitionGraph E B e) := by
  have dom : ZFSet.range (fun x : B.hull a => x.val) = B.hull a := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨x, eq⟩ => eq ▸ x.property, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
  have hf := graph_isFunc (d := fun x : B.hull a => x.val)
    (f := fun x => (B.hullMap E.sep_ok e x).val) Subtype.val_injective
    (fun x => (B.hullMap E.sep_ok e x).property)
  rw [dom] at hf
  exact hf

include laws hκ in
theorem transitionGraph_mem (ha : a < κ.ord) (hb : b < κ.ord) (e : a.ToType ↪o b.ToType) :
    transitionGraph E B e ∈ V κ :=
  (ZFSet.isTransitive_vonNeumann _).mem_trans
    (ZFSet.mem_funs.mpr (transitionGraph_isFunc E B e))
    (funs_mem hκ (laws.2.2.2.2.1 a ha).1 (laws.2.2.2.2.1 b hb).1)

include laws in
theorem limit_transition (hl : Order.IsSuccLimit a) (h : a ≤ b) :
    B.hull a ⊆ B.hull b ∧
    ∀ (x : B.hull a) (y : ZFSet.{u}),
      ZFSet.pair x.val y ∈ transitionGraph E B (Bank.inc h) ↔ x.val = y := by
  have fix := laws.2.2.2.2.2.2.2.1 a b hl h
  constructor
  · intro z hz
    have hz' := (B.hullMap E.sep_ok (Bank.inc h) ⟨z, hz⟩).property
    rw [fix] at hz'
    exact hz'
  · intro x y
    rw [pair_mem_transitionGraph, fix]

end Transition

/-- Every name through γ is sent to its original term class. -/
def nameGraph (a : Ordinal.{u}) : ZFSet.{u} :=
  ordGraph (fun i : (γ + 1).ToType => qcode B (B.named a i))

theorem nameGraph_isFunc (a : Ordinal.{u}) :
    ZFSet.IsFunc (γ + 1).toZFSet (qDomain B a) (nameGraph B a) :=
  ordGraph_isFunc (fun i => ZFSet.mem_range_self (B.named a i))

theorem pair_mem_nameGraph (a : Ordinal.{u}) (i : (γ + 1).ToType) (q : ZFSet.{u}) :
    ZFSet.pair (i : Ordinal).toZFSet q ∈ nameGraph B a ↔ qcode B (B.named a i) = q :=
  pair_mem_ordGraph _ i q

include hκ hγ in
theorem nameGraph_mem (ha : a < κ.ord) : nameGraph B a ∈ V κ :=
  ordGraph_mem hκ ((Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).add_one_lt hγ)
    (qDomain_mem B hκ hγ ha) (fun i => ZFSet.mem_range_self (B.named a i))

include laws in
theorem collapse_names (a : Ordinal.{u}) (i : (γ + 1).ToType) (z : ZFSet.{u}) :
    (∃ q, ZFSet.pair (i : Ordinal).toZFSet q ∈ nameGraph B a ∧
      ZFSet.pair q z ∈ collapseGraph B a) ↔ (i : Ordinal).toZFSet = z := by
  have hn := laws.1.names
  have he := B.collapse_named_le (γ := γ + 1) a id hn (i : Ordinal)
    i.toOrd.property.le i (hn i)
  simp only [pair_mem_nameGraph]
  constructor
  · rintro ⟨q, rfl, hz⟩
    rwa [pair_mem_collapseGraph, he] at hz
  · intro hz
    exact ⟨_, rfl, (pair_mem_collapseGraph B _ _).mpr (he.trans hz)⟩

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {κ : Cardinal.{u}} {W A D R T : ZFSet.{u}} {m k : ℕ}

/-- Inputs are ordinal domain, relation, root position, ambient domain,
and a syntax-and-assignment row. The predicate parameter is bound in V κ. -/
def rootedFormula (hκ : κ.IsInaccessible) : language.Formula (Fin 5) :=
  let d : Fin 5 ⊕ Fin 1 := .inl 0
  let e : Fin 5 ⊕ Fin 1 := .inl 1
  let r : Fin 5 ⊕ Fin 1 := .inl 2
  let x : Fin 5 ⊕ Fin 1 := .inr 0
  ((rootFormula.relabel ![d,e,r,x]) ⊓
    ((satFormula hκ).relabel ![.inl 3,x,.inl 4])).iExs (Fin 1)

private theorem realize_rootedFormula (hκ : κ.IsInaccessible) (d e r H z : V κ) :
    @Formula.Realize language _ (structureOn ∅ (V κ)) _ (rootedFormula hκ) ![d,e,r,H,z] ↔
      ∃ x : V κ, @Formula.Realize language _ (structureOn ∅ (V κ)) _ rootFormula ![d,e,r,x] ∧
        @Formula.Realize language _ (structureOn ∅ (V κ)) _ (satFormula hκ) ![H,x,z] := by
  let := structureOn ∅ (V κ)
  simp only [rootedFormula, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel]
  have eq4 (w : Fin 1 → ↥(V κ)) :
      Sum.elim ![d,e,r,H,z] w ∘
      (![.inl 0,.inl 1,.inl 2,.inr 0] : Fin 4 → Fin 5 ⊕ Fin 1) = ![d,e,r,w 0] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => rw [Fin.eq_zero i]; rfl
  have eq3 (w : Fin 1 → ↥(V κ)) :
      Sum.elim ![d,e,r,H,z] w ∘
      (![.inl 3,.inr 0,.inl 4] : Fin 3 → Fin 5 ⊕ Fin 1) = ![H,w 0,z] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => rw [Fin.eq_zero i]; rfl
  simp only [eq4, eq3]
  exact ⟨fun ⟨w,h⟩ => ⟨w 0,h⟩, fun ⟨x,h⟩ => ⟨fun _ => x,h⟩⟩

variable {γ : Ordinal.{u}} {x : ZFSet.{u}}
  (e : γ.ToType ≃ ↥T) (E : γ.ToType → γ.ToType → Prop)
  (he : ∀ i j, E i j ↔ (e i).val ∈ (e j).val)
  (hκ : κ.IsInaccessible) (hγ : γ < κ.ord) (hT : T ∈ V κ) (ht : T.IsTransitive)
  (r : γ.ToType) (hx : x ∈ T) (hr : (e r).val = x)

include e he hT ht hx hr

/-- The same distinguished point works for every arity, every finite
assignment and every actual domain in the universe. -/
theorem rooted_satisfaction (hD : D ∈ V κ)
    (φ : language.BoundedFormula (Fin m) k) (v : Fin m → ↥D) (w : Fin k → ↥D) :
    @Formula.Realize language _ (structureOn ∅ (V κ)) _ (rootedFormula hκ)
      ![⟨_,ord_mem hγ⟩, ⟨_,ordRelation_mem hκ hγ E⟩, ⟨_,position_mem hγ r⟩,
        ⟨D,hD⟩, ⟨_,row_mem φ v w hκ hD⟩] ↔
    @BoundedFormula.Realize language _ (structureOn x D) _ _ φ v w := by
  have h := (ordinal_decode e E he hκ hγ hT ht r hx hr).2.2
  have hx' := (ZFSet.isTransitive_vonNeumann _).mem_trans hx hT
  rw [realize_rootedFormula, ← satisfaction hκ hD hx']
  constructor
  · rintro ⟨y,hy,hz⟩
    have eq : y = ⟨x,hx'⟩ := Subtype.ext ((h y).mp hy)
    rwa [eq] at hz
  · exact fun hz => ⟨⟨x,hx'⟩, (h _).mpr rfl, hz⟩

theorem rooted_parameter (φ : language.Formula (Fin m)) (j : Fin m → γ.ToType) :
    @Formula.Realize language _ (structureOn ∅ (V κ)) _ (rootedFormula hκ)
      ![⟨_,ord_mem hγ⟩, ⟨_,ordRelation_mem hκ hγ E⟩, ⟨_,position_mem hγ r⟩,
        ⟨T,hT⟩, ⟨_,row_mem φ (e ∘ j) default hκ hT⟩] ↔
    @Formula.Realize language _ (ordinalStructure E r) _ φ j :=
  (rooted_satisfaction e E he hκ hγ hT ht r hx hr hT φ (e ∘ j) default).trans
    (parameter_transfer e E he r hr φ j)

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative
universe u
noncomputable section

variable {κ : Cardinal.{u}} {I : Type}

/-- The two laws on term codes, read through the quotient and collapse graphs. -/
def TermLaws (W P M Q C : ZFSet.{u}) : Prop :=
  (∀ t g q x : W, ZFSet.pair t.val g.val ∈ P → ZFSet.pair t.val q.val ∈ Q →
    ZFSet.pair q.val x.val ∈ C → x.val.IsOrdinal → x.val ∈ g.val) ∧
  (∀ t u g q r x y : W, ZFSet.pair t.val (ZFSet.pair u.val g.val) ∈ M →
    ZFSet.pair t.val q.val ∈ Q → ZFSet.pair u.val r.val ∈ Q →
    ZFSet.pair q.val x.val ∈ C → ZFSet.pair r.val y.val ∈ C →
    x.val ∈ g.val → x.val = y.val)

theorem DefP.ordinalVar (i : I) : DefP (κ := κ) (fun v => (v i).val.IsOrdinal) := by
  refine ⟨ordinalFormula.relabel (fun _ => i), fun v => ?_⟩
  let := structureOn ∅ (V κ)
  rw [Formula.realize_relabel]
  have e : v ∘ (fun _ : Fin 1 => i) = Fin.cons (α := fun _ => ↥(V κ)) (v i) Fin.elim0 := by
    funext j
    rw [Fin.eq_zero j]
    rfl
  rw [e]
  exact realize_ordinalFormula ∅ (V κ) (ZFSet.isTransitive_vonNeumann _) (v i)

theorem DefP.termLaws (hκ : κ.IsInaccessible)
    {P M Q C : (I → ↥(V κ)) → ZFSet.{u}}
    (hP : DefF P) (hM : DefF M) (hQ : DefF Q) (hC : DefF C) :
    DefP (fun v => TermLaws (V κ) (P v) (M v) (Q v) (C v)) := by
  let ρ : I → I ⊕ Fin 4 := Sum.inl
  have f (i : Fin 4) := DefF.var (κ := κ) (I := I ⊕ Fin 4) (.inr i)
  have hp := ((f 0).pair (f 1) hκ).mem (hP.reindex ρ)
  have hq := ((f 0).pair (f 2) hκ).mem (hQ.reindex ρ)
  have hc := ((f 2).pair (f 3) hκ).mem (hC.reindex ρ)
  have ho := DefP.ordinalVar (κ := κ) (I := I ⊕ Fin 4) (.inr 3)
  have first := (hp.imp (hq.imp (hc.imp (ho.imp ((f 3).mem (f 1)))))).alls
  let σ : I → I ⊕ Fin 7 := Sum.inl
  have j (i : Fin 7) := DefF.var (κ := κ) (I := I ⊕ Fin 7) (.inr i)
  have hm := ((j 0).pair ((j 1).pair (j 2) hκ) hκ).mem (hM.reindex σ)
  have ht := ((j 0).pair (j 3) hκ).mem (hQ.reindex σ)
  have hu := ((j 1).pair (j 4) hκ).mem (hQ.reindex σ)
  have hx := ((j 3).pair (j 5) hκ).mem (hC.reindex σ)
  have hy := ((j 4).pair (j 6) hκ).mem (hC.reindex σ)
  have he := ((j 5).mem (j 2)).imp ((j 5).eq (j 6))
  have second := (hm.imp (ht.imp (hu.imp (hx.imp (hy.imp he))))).alls
  apply (first.and second).congr
  intro v
  exact ⟨fun h => ⟨fun t g q x => h.1 ![t,g,q,x], fun t u g q r x y => h.2 ![t,u,g,q,r,x,y]⟩,
    fun h => ⟨fun w => h.1 (w 0) (w 1) (w 2) (w 3),
      fun w => h.2 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)⟩⟩

private theorem termLaws_def (hκ : κ.IsInaccessible) :
    DefP (fun v : Fin 4 → ↥(V κ) =>
      TermLaws (V κ) (v 0).val (v 1).val (v 2).val (v 3).val) :=
  DefP.termLaws hκ (DefF.var 0) (DefF.var 1) (DefF.var 2) (DefF.var 3)

def termLawsFormula (hκ : κ.IsInaccessible) : language.Formula (Fin 4) :=
  (termLaws_def hκ).choose

theorem realize_termLaws (hκ : κ.IsInaccessible) (P M Q C : V κ) :
    @Formula.Realize language _ (structureOn ∅ (V κ)) _ (termLawsFormula hκ) ![P,M,Q,C] ↔
      TermLaws (V κ) P.val M.val Q.val C.val :=
  (termLaws_def hκ).choose_spec ![P,M,Q,C]

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
universe u
noncomputable section

variable {κ : Cardinal.{u}} {γ a : Ordinal.{u}}
  {X : ZFSet.{u}} [skolemLanguage.{u}.Structure ↥X]
  (B : Bank skolemLanguage.{u} X (γ + 1).ToType)

private theorem moved_support (t : Terms skolemLanguage.{u} (γ + 1).ToType a)
    (d : a.ToType → a.ToType) :
    (t.relabel (Sum.map d id)).varFinsetLeft = t.varFinsetLeft.image d := by
  induction t with
  | var i => cases i <;> simp
  | func _ _ ih => simp [ih, Finset.biUnion_image]

/-- Place the term, cut and relabeled term together in the original bank.
The map only needs to be strictly increasing on the term's support. -/
theorem shift_quotient (hi : ∀ i j, i < j → (B.point i).val ∈ (B.point j).val)
    (tail : B.TailEquality) (t : Terms skolemLanguage.{u} (γ + 1).ToType a)
    (i : a.ToType) (d : a.ToType → a.ToType) (hd : StrictMonoOn d ↑t.varFinsetLeft)
    (early : ∀ j ∈ t.varFinsetLeft, j < i → d j = j)
    (late : ∀ j ∈ t.varFinsetLeft, i ≤ j → i ≤ d j)
    (ht : B.Mem a (Quotient.mk _ t) (B.generator i)) :
    Quotient.mk (B.termSetoid a) t = Quotient.mk _ (t.relabel (Sum.map d id)) := by
  let w : Terms skolemLanguage.{u} (γ + 1).ToType a := .var (.inl i)
  let r := t.relabel (Sum.map d id)
  obtain ⟨f, hf, H⟩ := B.simultaneous ![t, w, r]
  let S := ⋃ j : Fin 3, ((![t, w, r] j).varFinsetLeft : Set a.ToType)
  have st {j} (hj : j ∈ t.varFinsetLeft) : j ∈ S := Set.mem_iUnion.mpr ⟨0, hj⟩
  have si : i ∈ S := Set.mem_iUnion.mpr ⟨1, show i ∈ w.varFinsetLeft by simp [w]⟩
  have sd {j} (hj : j ∈ t.varFinsetLeft) : d j ∈ S := by
    refine Set.mem_iUnion.mpr ⟨2, show d j ∈ r.varFinsetLeft from ?_⟩
    unfold r
    rw [moved_support]
    exact Finset.mem_image_of_mem d hj
  have low : (B.eval f t).val ∈ (B.point (f i)).val := (H 0 1).2.mp ht
  have eq := Bank.remarkable hi tail t i (f i) f (f ∘ d)
    (fun _ hj _ hk hjk => hf (st hj) (st hk) hjk)
    (fun _ hj _ hk hjk => hf (sd hj) (sd hk) (hd hj hk hjk))
    (fun j hj hji => ⟨congrArg f (early j hj hji).symm, hf (st hj) si hji⟩)
    (fun j hj hij => ⟨hf.monotoneOn si (st hj) hij,
      hf.monotoneOn si (sd hj) (late j hj hij)⟩) low
  have eq' : B.eval f t = B.eval f r := by
    unfold r Bank.eval
    rw [Term.realize_relabel, Sum.elim_comp_map]
    exact eq
  exact (B.eq_iff t r).mpr ((H 0 2).1.mpr eq')

theorem shift_atHull {s : skolemLanguage.{u}.Functions 2} (hs : Separates X s)
    (hi : ∀ i j, i < j → (B.point i).val ∈ (B.point j).val)
    (tail : B.TailEquality) (t : Terms skolemLanguage.{u} (γ + 1).ToType a)
    (i : a.ToType) (d : a.ToType → a.ToType) (hd : StrictMonoOn d ↑t.varFinsetLeft)
    (early : ∀ j ∈ t.varFinsetLeft, j < i → d j = j)
    (late : ∀ j ∈ t.varFinsetLeft, i ≤ j → i ≤ d j)
    (ht : (B.atHull t).val ∈ B.collapse (B.generator i)) :
    (B.atHull t).val = (B.atHull (t.relabel (Sum.map d id))).val :=
  congrArg B.collapse (shift_quotient B hi tail t i d hd early late
    ((B.collapse_mem_iff hs _ _).mp ht))

/-- Codes of terms using only generators before the specified cut. -/
def prior (a : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ (t : Terms skolemLanguage.{u} (γ + 1).ToType a) (i : a.ToType),
    z = ZFSet.pair (bankTermCode a γ t) (B.collapse (B.generator i)) ∧
    ∀ j ∈ t.varFinsetLeft, j < i) (ZFSet.prod (termDomain a γ) (B.hull a))

theorem pair_mem_prior (x g : ZFSet.{u}) : ZFSet.pair x g ∈ prior B a ↔
    ∃ (t : Terms skolemLanguage.{u} (γ + 1).ToType a) (i : a.ToType),
      x = bankTermCode a γ t ∧ g = B.collapse (B.generator i) ∧
      ∀ j ∈ t.varFinsetLeft, j < i := by
  constructor
  · intro h
    obtain ⟨-, t, i, e, he⟩ := ZFSet.mem_sep.mp h
    obtain ⟨ex, eg⟩ := ZFSet.pair_inj.mp e
    exact ⟨t, i, ex, eg, he⟩
  · rintro ⟨t, i, rfl, rfl, he⟩
    exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
      ⟨ZFSet.mem_range_self t, ZFSet.mem_range_self (B.generator i)⟩, t, i, rfl, he⟩

/-- All admissible changes of the tail, independently of the values of
the two terms. The third component records the collapsed cut. -/
def moves (a : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ (t : Terms skolemLanguage.{u} (γ + 1).ToType a)
    (i : a.ToType) (d : a.ToType → a.ToType),
    z = ZFSet.pair (bankTermCode a γ t)
      (ZFSet.pair (bankTermCode a γ (t.relabel (Sum.map d id))) (B.collapse (B.generator i))) ∧
    StrictMonoOn d ↑t.varFinsetLeft ∧ (∀ j ∈ t.varFinsetLeft, j < i → d j = j) ∧
      (∀ j ∈ t.varFinsetLeft, i ≤ j → i ≤ d j))
    (ZFSet.prod (termDomain a γ) (ZFSet.prod (termDomain a γ) (B.hull a)))

theorem pair_mem_moves (x y g : ZFSet.{u}) : ZFSet.pair x (ZFSet.pair y g) ∈ moves B a ↔
    ∃ (t : Terms skolemLanguage.{u} (γ + 1).ToType a)
      (i : a.ToType) (d : a.ToType → a.ToType),
      x = bankTermCode a γ t ∧ y = bankTermCode a γ (t.relabel (Sum.map d id)) ∧
      g = B.collapse (B.generator i) ∧ StrictMonoOn d ↑t.varFinsetLeft ∧
      (∀ j ∈ t.varFinsetLeft, j < i → d j = j) ∧
      (∀ j ∈ t.varFinsetLeft, i ≤ j → i ≤ d j) := by
  constructor
  · intro h
    obtain ⟨-, t, i, d, e, hd⟩ := ZFSet.mem_sep.mp h
    obtain ⟨ex, e'⟩ := ZFSet.pair_inj.mp e
    obtain ⟨ey, eg⟩ := ZFSet.pair_inj.mp e'
    exact ⟨t, i, d, ex, ey, eg, hd⟩
  · rintro ⟨t, i, d, rfl, rfl, rfl, hd⟩
    exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
      ⟨ZFSet.mem_range_self t, ZFSet.pair_mem_prod.mpr
        ⟨ZFSet.mem_range_self (t.relabel (Sum.map d id)), ZFSet.mem_range_self (B.generator i)⟩⟩,
      t, i, d, rfl, hd⟩

theorem moves_atHull {s : skolemLanguage.{u}.Functions 2} (hs : Separates X s)
    (hi : ∀ i j, i < j → (B.point i).val ∈ (B.point j).val)
    (tail : B.TailEquality) (t r : Terms skolemLanguage.{u} (γ + 1).ToType a)
    (g : ZFSet.{u}) (hm : ZFSet.pair (bankTermCode a γ t)
      (ZFSet.pair (bankTermCode a γ r) g) ∈ moves B a)
    (ht : (B.atHull t).val ∈ g) : (B.atHull t).val = (B.atHull r).val := by
  obtain ⟨p, i, d, et, er, rfl, hd, he, hl⟩ := (pair_mem_moves B _ _ _).mp hm
  obtain rfl := termCode_injective (variableCode_injective a γ) et
  obtain rfl := termCode_injective (variableCode_injective a γ) er
  exact shift_atHull B hs hi tail t i d hd he hl ht

theorem prior_mem (hκ : κ.IsInaccessible) (hγ : γ < κ.ord) (ha : a < κ.ord) :
    prior B a ∈ V κ :=
  ZFSet.mem_vonNeumann_of_subset ZFSet.sep_subset (prod_mem hκ (termDomain_mem hκ hγ ha)
    (B.hull_mem_vonNeumann hκ (parameter_card_lt hκ hγ) (small_skolemLanguage hκ) ha))

theorem moves_mem (hκ : κ.IsInaccessible) (hγ : γ < κ.ord) (ha : a < κ.ord) :
    moves B a ∈ V κ :=
  ZFSet.mem_vonNeumann_of_subset ZFSet.sep_subset (prod_mem hκ (termDomain_mem hκ hγ ha)
    (prod_mem hκ (termDomain_mem hκ hγ ha)
      (B.hull_mem_vonNeumann hκ (parameter_card_lt hκ hγ) (small_skolemLanguage hκ) ha)))

end
end IU.CardinalFoundation.Inside


namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {A : ZFSet.{u}}
  {κ : Cardinal.{u}} {γ a b : Ordinal.{u}} [skolemLanguage.{u}.Structure ↥(level A κ.ord)]
  {E : SourceExpansion skolemLanguage.{u} (level A κ.ord) A level}
  (B : Bank skolemLanguage.{u} (level A κ.ord) (γ + 1).ToType)
  {U : B.Unary A} (laws : HullConclusions E B U)
  (H : LevelObservation level) (hκ : κ.IsInaccessible) (hγ : γ < κ.ord)

include laws in
theorem internal_laws (ha : a < κ.ord) :
    @Formula.Realize language _ (structureOn ∅ (V κ)) _ (termLawsFormula hκ)
      ![⟨_,prior_mem B hκ hγ ha⟩, ⟨_,moves_mem B hκ hγ ha⟩,
        ⟨_,quotientGraph_mem B hκ hγ ha⟩, ⟨_,collapseGraph_mem B hκ hγ ha⟩] := by
  apply (realize_termLaws hκ _ _ _ _).mpr
  change TermLaws (V κ) (prior B a) (moves B a) (quotientGraph B a) (collapseGraph B a)
  constructor
  · intro t g q x ht hq hx ho
    obtain ⟨t',i,et,eg,he⟩ := (pair_mem_prior B _ _).mp ht
    rw [et,pair_mem_quotientGraph] at hq
    rw [← hq,pair_mem_collapseGraph] at hx
    rw [← hx] at ho
    rw [← hx,eg,B.collapse_mem_iff E.sep_ok]
    exact laws.2.2.2.2.2.1 a t' i he ho
  · intro t u g q r x y hm hq hr hx hy hg
    obtain ⟨t',i,d,et,eu,eg,hd,he,hl⟩ := (pair_mem_moves B _ _ _).mp hm
    rw [et,pair_mem_quotientGraph] at hq
    rw [eu,pair_mem_quotientGraph] at hr
    rw [← hq,pair_mem_collapseGraph] at hx
    rw [← hr,pair_mem_collapseGraph] at hy
    rw [← hx,eg] at hg
    rw [← hx,← hy]
    exact shift_atHull B E.sep_ok laws.1.increasing laws.1.tail t' i d hd he hl hg

include laws in
theorem internal_names (ha : a < κ.ord) (i : (γ + 1).ToType) (z : V κ) :
    (∃ q : V κ,
      @Formula.Realize language _ (structureOn ∅ (V κ)) _ edge
        ![⟨_,nameGraph_mem B hκ hγ ha⟩,
          ⟨_,position_mem ((Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).add_one_lt hγ) i⟩, q] ∧
      @Formula.Realize language _ (structureOn ∅ (V κ)) _ edge
        ![⟨_,collapseGraph_mem B hκ hγ ha⟩,q,z]) ↔ (i : Ordinal).toZFSet = z.val := by
  simp only [realize_edge (V κ) (ZFSet.isTransitive_vonNeumann _)]
  rw [← collapse_names B laws a i z.val]
  constructor
  · exact fun ⟨q,h⟩ => ⟨q.val,h⟩
  · rintro ⟨q,hq,hz⟩
    have h : q ∈ qDomain B a := by
      rw [← (pair_mem_nameGraph B a i q).mp hq]
      exact ZFSet.mem_range_self _
    exact ⟨⟨q,(ZFSet.isTransitive_vonNeumann _).mem_trans h (qDomain_mem B hκ hγ ha)⟩,hq,hz⟩

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {κ : Cardinal.{u}} {W A D R T : ZFSet.{u}} {m k : ℕ}

/-- The coded projection is precisely the element-to-class relation. -/
def Projection (W d p : ZFSet.{u}) : Prop :=
  ∀ t q : W, ZFSet.pair t.val q.val ∈ p ↔ q.val ∈ d ∧ t.val ∈ q.val

private theorem projection_def (hκ : κ.IsInaccessible) :
    DefP (fun v : Fin 2 → ↥(V κ) => Projection (V κ) (v 0).val (v 1).val) := by
  have f (i : Fin 2 ⊕ Fin 2) := DefF.var (κ := κ) i
  have t := f (.inr 0)
  have q := f (.inr 1)
  have hp := ((t.pair q hκ).mem (f (.inl 1))).iff ((q.mem (f (.inl 0))).and (t.mem q))
  exact hp.alls.congr fun _ =>
    ⟨fun h a b => h ![a,b], fun h w => h (w 0) (w 1)⟩

def projectionFormula (hκ : κ.IsInaccessible) : language.Formula (Fin 2) :=
  (projection_def hκ).choose

/-- Inputs are the coded quotient domain, its membership graph, the
transitive set, and the collapse graph, in that order. -/
def isoFormula : language.Formula (Fin 4) :=
  Decode.typed 1 0 0 ⊓ (Decode.transitive 2 ⊓ (Decode.typed 3 0 2 ⊓
    (Decode.total 0 3 ⊓ (Decode.onto 2 3 ⊓ Decode.transport 3 1))))

theorem realize_iso (ht : W.IsTransitive) (d r t g : W) :
    @Formula.Realize language _ (structureOn ∅ W) _ isoFormula ![d,r,t,g] ↔
      r.val ⊆ d.val.prod d.val ∧ t.val.IsTransitive ∧ g.val ⊆ d.val.prod t.val ∧
      (∀ j : W, j.val ∈ d.val → ∃ y : W, ZFSet.pair j.val y.val ∈ g.val) ∧
      (∀ y : W, y.val ∈ t.val → ∃ j : W, ZFSet.pair j.val y.val ∈ g.val) ∧
      ∀ j k y z : W, ZFSet.pair j.val y.val ∈ g.val → ZFSet.pair k.val z.val ∈ g.val →
        (j = k ↔ y = z) ∧ (ZFSet.pair j.val k.val ∈ r.val ↔ y.val ∈ z.val) := by
  simp only [isoFormula, Formula.realize_inf, Decode.read_typed ht, Decode.read_transitive ht,
    Decode.read_total ht, Decode.read_onto ht, Decode.read_transport ht]
  rfl

variable {γ a : Ordinal.{u}} {X : ZFSet.{u}} [skolemLanguage.{u}.Structure ↥X]
  (B : Bank skolemLanguage.{u} X (γ+1).ToType) (hκ : κ.IsInaccessible)
  (hγ : γ < κ.ord) (ha : a < κ.ord) {s : skolemLanguage.{u}.Functions 2}

theorem internal_projection :
    @Formula.Realize language _ (structureOn ∅ (V κ)) _ (projectionFormula hκ)
      ![⟨_,qDomain_mem B hκ hγ ha⟩,⟨_,quotientGraph_mem B hκ hγ ha⟩] := by
  apply ((projection_def hκ).choose_spec _).mpr
  change Projection (V κ) (qDomain B a) (quotientGraph B a)
  intro t q
  rw [quotientGraph,pair_mem_graph]
  constructor
  · rintro ⟨u,hu,hq⟩
    rw [← hu,← hq]
    exact ⟨ZFSet.mem_range_self _, (mem_qcode B _ _).mpr rfl⟩
  · rintro ⟨hq,ht⟩
    obtain ⟨p,hp⟩ := ZFSet.mem_range.mp hq
    rw [← hp] at ht
    obtain ⟨-,u,hu,he⟩ := ZFSet.mem_sep.mp ht
    exact ⟨u,hu,he.symm ▸ hp⟩

theorem internal_iso (hs : Separates X s) :
    @Formula.Realize language _ (structureOn ∅ (V κ)) _ isoFormula
      ![⟨_,qDomain_mem B hκ hγ ha⟩,⟨_,qRelation_mem B hκ hγ ha⟩,
        ⟨_,small_hull B hκ hγ ha⟩,⟨_,collapseGraph_mem B hκ hγ ha⟩] := by
  have ht := ZFSet.isTransitive_vonNeumann κ.ord
  apply (realize_iso ht _ _ _ _).mpr
  refine ⟨qRelation_subset B a, B.hull_transitive a, (collapseGraph_isFunc B a).1, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨q,hq⟩ := ZFSet.mem_range.mp hj
    change qcode B q = j.val at hq
    refine ⟨⟨B.collapse q,ht.mem_trans (ZFSet.mem_range_self q) (small_hull B hκ hγ ha)⟩,?_⟩
    rw [← hq]
    exact (pair_mem_collapseGraph B _ _).mpr rfl
  · intro y hy
    obtain ⟨q,hq⟩ := ZFSet.mem_range.mp hy
    exact ⟨⟨qcode B q,ht.mem_trans (ZFSet.mem_range_self q) (qDomain_mem B hκ hγ ha)⟩,
      (pair_mem_collapseGraph B _ _).mpr hq⟩
  · intro j k y z hj hk
    change ZFSet.pair j.val y.val ∈ collapseGraph B a at hj
    change ZFSet.pair k.val z.val ∈ collapseGraph B a at hk
    obtain ⟨p,hp,hx⟩ := pair_mem_graph.mp hj
    obtain ⟨q,hq,hy⟩ := pair_mem_graph.mp hk
    change (j = k ↔ y = z) ∧ (ZFSet.pair j.val k.val ∈ qRelation B a ↔ y.val ∈ z.val)
    rw [Subtype.ext_iff,Subtype.ext_iff,← hp,← hq,← hx,← hy,pair_mem_qRelation,
      B.collapse_mem_iff hs, (qcode_injective B a).eq_iff]
    exact ⟨(B.collapse_injective (a := a) hs).eq_iff.symm, Iff.rfl⟩

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {κ : Cardinal.{u}} {W A D R T : ZFSet.{u}} {m k : ℕ}

def VarValue (W Q C : ZFSet.{u}) (tag : ℕ) (i y : W) : Prop :=
  ∃ q : W, ZFSet.pair (node (numeral 0) (numeral tag) i.val) q.val ∈ Q ∧
    ZFSet.pair q.val y.val ∈ C

def Coordinates (W a b Q C : ZFSet.{u}) : Prop :=
  (∀ i : W, i.val ∈ b → VarValue W Q C 1 i i) ∧
  (∀ i : W, i.val ∈ a → ∃ x : W, VarValue W Q C 0 i x ∧ x.val.IsOrdinal) ∧
  (∀ i j x y : W, i.val ∈ a → j.val ∈ a → i.val ∈ j.val →
    VarValue W Q C 0 i x → VarValue W Q C 0 j y → x.val ∈ y.val)

theorem DefP.varValue (hκ : κ.IsInaccessible) {I : Type} (p c : I) (tag : ℕ) (i y : I) :
    DefP (κ := κ) (fun v => VarValue (V κ) (v p).val (v c).val tag (v i) (v y)) := by
  have f (j : I) := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inl j)
  have q := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)
  have t := (DefF.numeral_const hκ 0).node (DefF.numeral_const hκ tag) (f i) hκ
  exact (((t.pair q hκ).mem (f p)).and ((q.pair (f y) hκ).mem (f c))).ex

private theorem coordinates_def (hκ : κ.IsInaccessible) :
    DefP (fun v : Fin 4 → ↥(V κ) =>
      Coordinates (V κ) (v 0).val (v 1).val (v 2).val (v 3).val) := by
  have f (j : Fin 4 ⊕ Fin 1) := DefF.var (κ := κ) j
  have nm := ((f (.inr 0)).mem (f (.inl 1))).imp
    (DefP.varValue hκ (.inl 2) (.inl 3) 1 (.inr 0) (.inr 0))
  have g := DefP.varValue hκ (I := (Fin 4 ⊕ Fin 1) ⊕ Fin 1)
    (.inl (.inl 2)) (.inl (.inl 3)) 0 (.inl (.inr 0)) (.inr 0)
  have gen := ((f (.inr 0)).mem (f (.inl 0))).imp (g.and (DefP.ordinalVar (.inr 0))).ex
  have z (j : Fin 4) := DefF.var (κ := κ) (I := Fin 4 ⊕ Fin 4) (.inr j)
  have l := DefF.var (κ := κ) (I := Fin 4 ⊕ Fin 4) (.inl 0)
  have v (i j : Fin 4) := DefP.varValue hκ (I := Fin 4 ⊕ Fin 4) (.inl 2) (.inl 3) 0
    (.inr i) (.inr j)
  have mono := ((z 0).mem l).imp (((z 1).mem l).imp (((z 0).mem (z 1)).imp
    ((v 0 2).imp ((v 1 3).imp ((z 2).mem (z 3))))))
  exact nm.all.and (gen.all.and (mono.alls.congr fun _ =>
    ⟨fun h i j x y => h ![i,j,x,y], fun h w => h (w 0) (w 1) (w 2) (w 3)⟩))

def coordinatesFormula (hκ : κ.IsInaccessible) : language.Formula (Fin 4) :=
  (coordinates_def hκ).choose

end
end IU.CardinalFoundation.Inside


namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {A : ZFSet.{u}}
  {κ : Cardinal.{u}} {γ a b : Ordinal.{u}} [skolemLanguage.{u}.Structure ↥(level A κ.ord)]
  {E : SourceExpansion skolemLanguage.{u} (level A κ.ord) A level}
  (B : Bank skolemLanguage.{u} (level A κ.ord) (γ + 1).ToType)
  {U : B.Unary A} (laws : HullConclusions E B U)
  (H : LevelObservation level) (hκ : κ.IsInaccessible) (hγ : γ < κ.ord)

include hκ hγ in
theorem gen_value (ha : a < κ.ord) (i : a.ToType) (z y : V κ)
    (hi : (i : Ordinal).toZFSet = z.val) :
    VarValue (V κ) (quotientGraph B a) (collapseGraph B a) 0 z y ↔
      B.collapse (B.generator i) = y.val := by
  unfold VarValue
  rw [← hi]
  change (∃ q : V κ,
    ZFSet.pair (bankTermCode a γ (.var (.inl i))) q.val ∈ quotientGraph B a ∧
    ZFSet.pair q.val y.val ∈ collapseGraph B a) ↔ _
  simp only [pair_mem_quotientGraph]
  constructor
  · rintro ⟨q,hq,hy⟩
    rw [← hq,pair_mem_collapseGraph] at hy
    exact hy
  · intro hy
    have hq : qcode B (B.generator i) ∈ V κ :=
      (ZFSet.isTransitive_vonNeumann _).mem_trans (ZFSet.mem_range_self _)
        (qDomain_mem B hκ hγ ha)
    exact ⟨⟨_,hq⟩,rfl,(pair_mem_collapseGraph B _ _).mpr hy⟩

include laws in
theorem internal_coordinates (ha : a < κ.ord) :
    @Formula.Realize language _ (structureOn ∅ (V κ)) _ (coordinatesFormula hκ)
      ![⟨_,ord_mem ha⟩, ⟨_,ord_mem ((Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).add_one_lt hγ)⟩,
        ⟨_,quotientGraph_mem B hκ hγ ha⟩, ⟨_,collapseGraph_mem B hκ hγ ha⟩] := by
  apply ((coordinates_def hκ).choose_spec _).mpr
  change Coordinates (V κ) a.toZFSet (γ+1).toZFSet (quotientGraph B a) (collapseGraph B a)
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [← ord_domain] at hz
    obtain ⟨i,hi⟩ := ZFSet.mem_range.mp hz
    obtain ⟨q,hq,hc⟩ := (collapse_names B laws a i z.val).mpr hi
    rw [pair_mem_nameGraph] at hq
    have hm : q ∈ qDomain B a := hq ▸ ZFSet.mem_range_self _
    refine ⟨⟨_,(ZFSet.isTransitive_vonNeumann _).mem_trans hm (qDomain_mem B hκ hγ ha)⟩,?_,hc⟩
    rw [← hi]
    exact (pair_mem_quotientGraph B (.var (.inr i)) q).mpr hq
  · intro z hz
    rw [← ord_domain] at hz
    obtain ⟨i,hi⟩ := ZFSet.mem_range.mp hz
    have hm : B.collapse (B.generator i) ∈ V κ :=
      (ZFSet.isTransitive_vonNeumann _).mem_trans (ZFSet.mem_range_self _)
        (small_hull B hκ hγ ha)
    exact ⟨⟨_,hm⟩,(gen_value B hκ hγ ha i z _ hi).mpr rfl,
      B.collapse_generator_isOrdinal laws.1.ord i⟩
  · intro z w x y hz hw hzw hx hy
    rw [← ord_domain] at hz hw
    obtain ⟨i,hi⟩ := ZFSet.mem_range.mp hz
    obtain ⟨j,hj⟩ := ZFSet.mem_range.mp hw
    rw [← hi,← hj,Ordinal.toZFSet_mem_toZFSet_iff] at hzw
    rw [← (gen_value B hκ hγ ha i z x hi).mp hx,← (gen_value B hκ hγ ha j w y hj).mp hy]
    exact B.collapse_generator_mem laws.1.increasing
      ((@Ordinal.ToType.mk a).symm.lt_iff_lt.mp hzw)

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {κ : Cardinal.{u}} {W A D R T : ZFSet.{u}} {m k : ℕ}

abbrev Holds (κ : Cardinal.{u}) {I : Type} (φ : language.Formula I) (v : I → ↥(V κ)) :=
  @Formula.Realize language _ (structureOn ∅ (V κ)) _ φ v


end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {κ : Cardinal.{u}} {W A D R T : ZFSet.{u}} {m k : ℕ}

open Mark Presentation

/-- The address graphs use only the width, independently of the edge
set, the distinguished point and the choice of presentation. -/
def edgeAddresses (γ : Ordinal.{u}) :=
  graph (fun ij : γ.ToType × γ.ToType =>
    ZFSet.pair (ij.1 : Ordinal).toZFSet (ij.2 : Ordinal).toZFSet)
    (fun ij => (pairIndex ij.1 ij.2).toZFSet)

def rootAddresses (γ : Ordinal.{u}) :=
  ordGraph (fun i : γ.ToType => (tag (γ * γ) i).toZFSet)

variable {γ : Ordinal.{u}} (hκ : κ.IsInaccessible) (hγ : γ < κ.ord)
include hκ hγ in
theorem edgeAddresses_mem : edgeAddresses γ ∈ V κ := by
  apply graph_mem hκ
  · simp only [Cardinal.mk_prod,Cardinal.mk_toType,Cardinal.lift_id]
    exact Cardinal.mul_lt_of_lt hκ.aleph0_lt.le (Cardinal.lt_ord.mp hγ) (Cardinal.lt_ord.mp hγ)
  · exact fun ij => pair_mem hκ (position_mem hγ ij.1) (position_mem hγ ij.2)
  · exact fun ij => ord_mem ((pairIndex_lt ij.1 ij.2).trans
      ((lt_tag _ _).trans (track_bound hκ hγ)))

include hκ hγ in
theorem rootAddresses_mem : rootAddresses γ ∈ V κ :=
  ordGraph_mem hκ hγ (ord_mem (track_bound hκ hγ))
    (fun i => Ordinal.toZFSet_mem_toZFSet_iff.mpr ((add_lt_add_iff_left _).mpr i.toOrd.property))

def Hit (W A G z : ZFSet.{u}) : Prop :=
  ∃ w : W, ZFSet.pair z w.val ∈ G ∧ w.val ∈ A

def ReadTrack (W A K H R i : ZFSet.{u}) : Prop :=
  (∀ z : W, z.val ∈ R ↔ Hit W A K z.val) ∧ Hit W A H i

include hκ in
theorem DefP.hit {I : Type} (a g z : I) :
    DefP (κ := κ) (fun v => Hit (V κ) (v a).val (v g).val (v z).val) := by
  have f (i : I) := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inl i)
  have w := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)
  exact ((((f z).pair w hκ).mem (f g)).and (w.mem (f a))).ex

include hκ in
private theorem readTrack_def : DefP (fun v : Fin 5 → ↥(V κ) =>
    ReadTrack (V κ) (v 0).val (v 1).val (v 2).val (v 3).val (v 4).val) := by
  have f (i : Fin 5 ⊕ Fin 1) := DefF.var (κ := κ) i
  exact (((f (.inr 0)).mem (f (.inl 3))).iff
    (DefP.hit hκ (.inl 0) (.inl 1) (.inr 0))).all.and (DefP.hit hκ 0 2 4)

def trackFormula (hκ : κ.IsInaccessible) : language.Formula (Fin 5) := (readTrack_def hκ).choose

variable (E : γ.ToType → γ.ToType → Prop) (r : γ.ToType)

theorem realize_track (hA : A ∈ V κ) (ha : A = ordinalTrack E r) (d i : V κ) :
    Holds κ (trackFormula hκ) ![⟨_,hA⟩, ⟨_,edgeAddresses_mem hκ hγ⟩,
      ⟨_,rootAddresses_mem hκ hγ⟩,d,i] ↔ d.val = ordRelation E ∧ i.val = (r : Ordinal).toZFSet := by
  subst A
  apply ((readTrack_def hκ).choose_spec _).trans
  change ReadTrack (V κ) (ordinalTrack E r) (edgeAddresses γ) (rootAddresses γ) d.val i.val ↔ _
  have ht := ZFSet.isTransitive_vonNeumann κ.ord
  have H (z : V κ) : Hit (V κ) (ordinalTrack E r) (edgeAddresses γ) z.val ↔
      z.val ∈ ordRelation E := by
    constructor
    · rintro ⟨w,hj,hw⟩
      obtain ⟨⟨j,k⟩,hz,he⟩ := pair_mem_graph.mp hj
      rw [← hz,pair_mem_ordRelation,← read_edge E r]
      exact he.symm ▸ hw
    · intro hz
      obtain ⟨-,j,k,hz,hjk⟩ := ZFSet.mem_sep.mp hz
      have hm := (read_edge E r j k).mpr hjk
      exact ⟨⟨_,ht.mem_trans hm hA⟩,pair_mem_graph.mpr ⟨(j,k),hz.symm,rfl⟩,hm⟩
  constructor
  · rintro ⟨hd,w,hw,he⟩
    obtain ⟨j,hj,eq⟩ := pair_mem_graph.mp hw
    have hr := (read_root E r j).mp (eq.symm ▸ he)
    subst j
    refine ⟨ZFSet.ext fun z => ?_,hj.symm⟩
    constructor
    · intro hz
      let t : V κ := ⟨z,ht.mem_trans hz d.property⟩
      exact (H t).mp ((hd t).mp hz)
    · intro hz
      let t : V κ := ⟨z,ht.mem_trans hz (ordRelation_mem hκ hγ E)⟩
      exact (hd t).mpr ((H t).mpr hz)
  · rintro ⟨hd,hi⟩
    have hm := (read_root E r r).mpr rfl
    rw [hd,hi]
    exact ⟨fun z => (H z).symm, ⟨_,ht.mem_trans hm hA⟩,
      pair_mem_graph.mpr ⟨r,rfl,rfl⟩,hm⟩

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {κ : Cardinal.{u}} {W A D R T : ZFSet.{u}} {m k : ℕ}

variable {γ a : Ordinal.{u}}

abbrev CodeTerm (a γ : Ordinal.{u}) := Terms skolemLanguage.{u} (γ+1).ToType a

def equalityTest : language.Formula (Fin 2) := (Term.var 0).equal (.var 1)
def membershipTest : language.Formula (Fin 2) := Relations.formula₂ (L := language) Rel.mem (.var 0) (.var 1)

/-- This test reduces a pair of target terms to its common sorted support.
It depends only on syntax, and needs no element of the index order. -/
def binaryTest (φ : language.Formula (Fin 2)) (t u : CodeTerm a γ) : TestIndex γ :=
  let s := t.varFinsetLeft ∪ u.varFinsetLeft
  ⟨s.card, 2, φ, ![Bank.number s t Finset.subset_union_left,
    Bank.number s u Finset.subset_union_right]⟩

def syntaxMap (a γ : Ordinal.{u}) (φ : language.Formula (Fin 2)) : ZFSet.{u} :=
  graph (fun p : CodeTerm a γ × CodeTerm a γ =>
    ZFSet.pair (bankTermCode a γ p.1) (bankTermCode a γ p.2))
    (fun p => testCode γ (binaryTest φ p.1 p.2))

theorem syntaxMap_mem (hκ : κ.IsInaccessible) (hγ : γ < κ.ord) (ha : a < κ.ord)
    (φ : language.Formula (Fin 2)) : syntaxMap a γ φ ∈ V κ := by
  apply graph_mem hκ
  · simp only [Cardinal.mk_prod, Cardinal.lift_id]
    exact Cardinal.mul_lt_of_lt hκ.aleph0_lt.le (term_card_lt hκ hγ ha) (term_card_lt hκ hγ ha)
  · exact fun p => pair_mem hκ (termCode_mem hκ (variableCode_mem hκ ha hγ) _)
      (termCode_mem hκ (variableCode_mem hκ ha hγ) _)
  · exact fun p => testCode_mem hκ hγ _

variable {X : ZFSet.{u}} [skolemLanguage.{u}.Structure ↥X]
  (B : Bank skolemLanguage.{u} X (γ+1).ToType) (hκ : κ.IsInaccessible)
  (hγ : γ < κ.ord) {s : skolemLanguage.{u}.Functions 2}
  (U : B.Unary A) (hs : Separates X s) (hwit : HasWitnesses skolemLanguage X A)

include U hs hwit in
theorem binary_truth (φ : language.Formula (Fin 2)) (t u : CodeTerm a γ) :
    testCode γ (binaryTest φ t u) ∈ testTruth B A ↔
      @Formula.Realize language _ (structureOn A X) _ φ
        ![B.eval (Bank.pairPlacement t u) t, B.eval (Bank.pairPlacement t u) u] := by
  let S := t.varFinsetLeft ∪ u.varFinsetLeft
  let p := Bank.pairPlacement.{u} t u
  let f (i : Fin S.card) := p (S.orderIsoOfFin rfl i)
  have hf : StrictMono f := by
    have hp : StrictMonoOn p ↑S := place_strict _ S.countable_toSet
    exact fun i j hij => hp (S.orderIsoOfFin rfl i).property (S.orderIsoOfFin rfl j).property
      ((S.orderIsoOfFin rfl).strictMono hij)
  rw [testCode_mem_truth,binaryTest,Bank.truth_at U hs hwit _ _ f hf]
  apply iff_of_eq
  apply congrArg (fun v => @Formula.Realize language _ (structureOn A X) _ φ v)
  apply funext
  rw [Fin.forall_fin_two]
  exact ⟨B.eval_number S t Finset.subset_union_left p,
    B.eval_number S u Finset.subset_union_right p⟩

include hκ hγ in
theorem hit_test (A : ZFSet.{u}) (φ : language.Formula (Fin 2)) (x y : ZFSet.{u}) :
    Hit (V κ) (testTruth B A) (syntaxMap a γ φ) (ZFSet.pair x y) ↔
    ∃ t u : CodeTerm a γ, bankTermCode a γ t = x ∧ bankTermCode a γ u = y ∧
      testCode γ (binaryTest φ t u) ∈ testTruth B A := by
  constructor
  · rintro ⟨z,hz,ht⟩
    obtain ⟨⟨t,u⟩,h,he⟩ := pair_mem_graph.mp hz
    exact ⟨t,u,(ZFSet.pair_inj.mp h).1,(ZFSet.pair_inj.mp h).2,he.symm ▸ ht⟩
  · rintro ⟨t,u,rfl,rfl,ht⟩
    exact ⟨⟨_,testCode_mem hκ hγ (binaryTest φ t u)⟩,pair_mem_graph.mpr ⟨(t,u),rfl,rfl⟩,ht⟩

include U hs hwit
theorem equality_truth (t u : CodeTerm a γ) :
    testCode γ (binaryTest equalityTest t u) ∈ testTruth B A ↔
    Quotient.mk (B.termSetoid a) t = Quotient.mk _ u := by
  let := structureOn A X
  rw [binary_truth B U hs hwit,equalityTest,Formula.realize_equal,B.eq_iff]
  rfl

theorem membership_truth (t u : CodeTerm a γ) :
    testCode γ (binaryTest membershipTest t u) ∈ testTruth B A ↔
    B.Mem a (Quotient.mk _ t) (Quotient.mk _ u) := by
  let := structureOn A X
  rw [binary_truth B U hs hwit,membershipTest,Formula.realize_rel₂,B.mem_iff]
  rfl

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {κ : Cardinal.{u}} {W A D R T : ZFSet.{u}} {m k : ℕ}

/-- Extraction from S, the term domain T and the two syntax maps E and M.
The outputs P, D and R are the projection, class domain and relation. -/
def Extract (W S T E M P D R : ZFSet.{u}) : Prop :=
  (∀ z : W, z.val ∈ P ↔ ∃ x q : W, z.val = ZFSet.pair x.val q.val ∧ x.val ∈ T ∧
    ∀ y : W, y.val ∈ q.val ↔ Hit W S E (ZFSet.pair y.val x.val)) ∧
  (∀ q : W, q.val ∈ D ↔ ∃ x : W, ZFSet.pair x.val q.val ∈ P) ∧
  (∀ z : W, z.val ∈ R ↔ ∃ x y q r : W, z.val = ZFSet.pair q.val r.val ∧
    ZFSet.pair x.val q.val ∈ P ∧ ZFSet.pair y.val r.val ∈ P ∧ Hit W S M (ZFSet.pair x.val y.val))

theorem DefP.hitPair (hκ : κ.IsInaccessible) {I : Type} (s g x y : I) :
    DefP (κ := κ) (fun v => Hit (V κ) (v s).val (v g).val (ZFSet.pair (v x).val (v y).val)) := by
  have f (i : I) := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inl i)
  have w := DefF.var (κ := κ) (I := I ⊕ Fin 1) (.inr 0)
  exact (((((f x).pair (f y) hκ).pair w hκ).mem (f g)).and (w.mem (f s))).ex

private theorem extract_def (hκ : κ.IsInaccessible) :
    DefP (fun v : Fin 7 → ↥(V κ) => Extract (V κ) (v 0).val (v 1).val (v 2).val
      (v 3).val (v 4).val (v 5).val (v 6).val) := by
  have f (i : Fin 7) := DefF.var (κ := κ) (I := Fin 7 ⊕ Fin 1) (.inl i)
  have z := DefF.var (κ := κ) (I := Fin 7 ⊕ Fin 1) (.inr 0)
  have x := DefF.var (κ := κ) (I := (Fin 7 ⊕ Fin 1) ⊕ Fin 2) (.inr 0)
  have q := DefF.var (κ := κ) (I := (Fin 7 ⊕ Fin 1) ⊕ Fin 2) (.inr 1)
  have y := DefF.var (κ := κ) (I := ((Fin 7 ⊕ Fin 1) ⊕ Fin 2) ⊕ Fin 1) (.inr 0)
  have eq := (y.mem q.lift).iff (DefP.hitPair hκ (.inl (.inl (.inl 0)))
    (.inl (.inl (.inl 2))) (.inr 0) (.inl (.inr 0)))
  have proj := (z.reindex Sum.inl).eq (x.pair q hκ)
  have cls := (proj.and ((x.mem ((f 1).reindex Sum.inl)).and eq.all)).exs
  have t := DefF.var (κ := κ) (I := (Fin 7 ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have dom := (z.mem (f 5)).iff (((t.pair z.lift hκ).mem (f 4).lift).ex)
  have a (i : Fin 4) := DefF.var (κ := κ) (I := (Fin 7 ⊕ Fin 1) ⊕ Fin 4) (.inr i)
  have arc (i j : Fin 4) := ((a i).pair (a j) hκ).mem ((f 4).reindex Sum.inl)
  have p := (z.reindex Sum.inl).eq ((a 2).pair (a 3) hκ)
  have hit := DefP.hitPair hκ (I := (Fin 7 ⊕ Fin 1) ⊕ Fin 4)
    (.inl (.inl 0)) (.inl (.inl 3)) (.inr 0) (.inr 1)
  have rel := (p.and ((arc 0 2).and ((arc 1 3).and hit))).exs
  apply (((z.mem (f 4)).iff cls).all.and (dom.all.and ((z.mem (f 6)).iff rel).all)).congr
  intro v
  apply and_congr _ (and_congr Iff.rfl _)
  · apply forall_congr'
    intro b
    exact iff_congr Iff.rfl ⟨fun ⟨w,h⟩ => ⟨w 0,w 1,h⟩,fun ⟨i,j,h⟩ => ⟨![i,j],h⟩⟩
  · apply forall_congr'
    intro b
    exact iff_congr Iff.rfl ⟨fun ⟨w,h⟩ => ⟨w 0,w 1,w 2,w 3,h⟩,
      fun ⟨i,j,k,l,h⟩ => ⟨![i,j,k,l],h⟩⟩

def extractFormula (hκ : κ.IsInaccessible) : language.Formula (Fin 7) := (extract_def hκ).choose

theorem realize_extract (hκ : κ.IsInaccessible) (s t e m p d r : V κ) :
    Holds κ (extractFormula hκ) ![s,t,e,m,p,d,r] ↔
      Extract (V κ) s.val t.val e.val m.val p.val d.val r.val :=
  (extract_def hκ).choose_spec _

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {κ : Cardinal.{u}} {W A D R T : ZFSet.{u}} {m k : ℕ}

theorem ext_in {X Y : ZFSet.{u}} (hX : X ∈ V κ) (hY : Y ∈ V κ)
    (h : ∀ z : V κ, z.val ∈ X ↔ z.val ∈ Y) : X = Y := by
  have ht := ZFSet.isTransitive_vonNeumann κ.ord
  apply ZFSet.ext
  intro z
  exact ⟨fun hz => (h ⟨_,ht.mem_trans hz hX⟩).mp hz,
    fun hz => (h ⟨_,ht.mem_trans hz hY⟩).mpr hz⟩

theorem Extract.unique {S E M P P' D' R' : ZFSet.{u}}
    (hp : P ∈ V κ) (hd : D ∈ V κ) (hr : R ∈ V κ)
    (hp' : P' ∈ V κ) (hd' : D' ∈ V κ) (hr' : R' ∈ V κ)
    (h : Extract (V κ) S T E M P D R) (h' : Extract (V κ) S T E M P' D' R') :
    P = P' ∧ D = D' ∧ R = R' := by
  have he := ext_in hp hp' (fun z => (h.1 z).trans (h'.1 z).symm)
  subst P'
  exact ⟨rfl,ext_in hd hd' (fun z => (h.2.1 z).trans (h'.2.1 z).symm),
    ext_in hr hr' (fun z => (h.2.2 z).trans (h'.2.2 z).symm)⟩

variable {γ a : Ordinal.{u}} {X : ZFSet.{u}} [skolemLanguage.{u}.Structure ↥X]
  (B : Bank skolemLanguage.{u} X (γ+1).ToType) (hκ : κ.IsInaccessible)
  (hγ : γ < κ.ord) (ha : a < κ.ord) {s : skolemLanguage.{u}.Functions 2}
  (U : B.Unary A) (hs : Separates X s) (hwit : HasWitnesses skolemLanguage X A)
include hκ hγ ha U hs hwit

theorem class_from_test (t : CodeTerm a γ) (q : V κ) :
    (∀ y : V κ, y.val ∈ q.val ↔ Hit (V κ) (testTruth B A) (syntaxMap a γ equalityTest)
        (ZFSet.pair y.val (bankTermCode a γ t))) ↔
      q.val = qcode B (Quotient.mk (B.termSetoid a) t) := by
  have read (y : V κ) :
      y.val ∈ qcode B (Quotient.mk (B.termSetoid a) t) ↔
      Hit (V κ) (testTruth B A) (syntaxMap a γ equalityTest)
        (ZFSet.pair y.val (bankTermCode a γ t)) := by
    rw [hit_test B hκ hγ]
    constructor
    · intro h
      obtain ⟨-,u,hu,he⟩ := ZFSet.mem_sep.mp h
      exact ⟨u,t,hu,rfl,(equality_truth B U hs hwit u t).mpr he⟩
    · rintro ⟨u,v,hu,hv,ht⟩
      obtain rfl := termCode_injective (variableCode_injective a γ) hv
      rw [← hu,mem_qcode]
      exact (equality_truth B U hs hwit _ _).mp ht
  constructor
  · intro h
    have hm : qcode B (Quotient.mk (B.termSetoid a) t) ∈ V κ :=
      (ZFSet.isTransitive_vonNeumann _).mem_trans (ZFSet.mem_range_self _)
        (qDomain_mem B hκ hγ ha)
    exact ext_in q.property hm fun y => (h y).trans (read y).symm
  · intro e
    rw [e]
    exact read

theorem extract_model :
    Extract (V κ) (testTruth B A) (termDomain a γ)
      (syntaxMap a γ equalityTest) (syntaxMap a γ membershipTest)
      (quotientGraph B a) (qDomain B a) (qRelation B a) := by
  have ht := ZFSet.isTransitive_vonNeumann κ.ord
  let term (t : CodeTerm a γ) : V κ :=
    ⟨_,termCode_mem hκ (variableCode_mem hκ ha hγ) t⟩
  let cl (q : B.Model a) : V κ :=
    ⟨_,ht.mem_trans (ZFSet.mem_range_self q) (qDomain_mem B hκ hγ ha)⟩
  have arc (q : B.Model a) : ZFSet.pair (term q.out).val (cl q).val ∈ quotientGraph B a :=
    (pair_mem_quotientGraph B q.out _).mpr (congrArg (qcode B) q.out_eq)
  refine ⟨?_,?_,?_⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨t,he⟩ := mem_graph.mp hz
      exact ⟨term t,cl (Quotient.mk _ t),he.symm,ZFSet.mem_range_self t,
        (class_from_test B hκ hγ ha U hs hwit t _).mpr rfl⟩
    · rintro ⟨x,q,hz,hx,hq⟩
      obtain ⟨t,he⟩ := ZFSet.mem_range.mp hx
      rw [← he] at hq
      have eq := (class_from_test B hκ hγ ha U hs hwit t q).mp hq
      rw [hz,← he,eq]
      exact (pair_mem_quotientGraph B t _).mpr rfl
  · intro q
    constructor
    · intro hq
      obtain ⟨p,hp⟩ := ZFSet.mem_range.mp hq
      rw [← hp]
      exact ⟨_,arc p⟩
    · rintro ⟨x,hx⟩
      exact (ZFSet.pair_mem_prod.mp ((quotientGraph_isFunc B a).1 hx)).2
  · intro z
    constructor
    · intro hz
      obtain ⟨-,p,q,he,hpq⟩ := ZFSet.mem_sep.mp hz
      refine ⟨_,_,_,_,he,arc p,arc q,(hit_test B hκ hγ A _ _ _).mpr
        ⟨p.out,q.out,rfl,rfl,(membership_truth B U hs hwit _ _).mpr ?_⟩⟩
      rwa [Quotient.out_eq,Quotient.out_eq]
    · rintro ⟨x,y,p,q,he,hp,hq,hm⟩
      obtain ⟨t,u,et,eu,h⟩ := (hit_test B hκ hγ A _ _ _).mp hm
      rw [← et,pair_mem_quotientGraph] at hp
      rw [← eu,pair_mem_quotientGraph] at hq
      rw [he,← hp,← hq,pair_mem_qRelation]
      exact (membership_truth B U hs hwit t u).mp h

/-- The truth set and syntax alone determine all three actual outputs.
No bank, evaluation or collapse parameter occurs in the formula. -/
theorem recover_model (p d r : V κ) :
    Holds κ (extractFormula hκ)
      ![⟨_,testTruth_mem B A hκ hγ⟩, ⟨_,termDomain_mem hκ hγ ha⟩,
        ⟨_,syntaxMap_mem hκ hγ ha equalityTest⟩, ⟨_,syntaxMap_mem hκ hγ ha membershipTest⟩,
        p,d,r] ↔ p.val = quotientGraph B a ∧ d.val = qDomain B a ∧ r.val = qRelation B a := by
  rw [realize_extract]
  have h := extract_model B hκ hγ ha U hs hwit
  constructor
  · exact fun e => e.unique p.property d.property r.property (quotientGraph_mem B hκ hγ ha)
      (qDomain_mem B hκ hγ ha) (qRelation_mem B hκ hγ ha) h
  · rintro ⟨hp,hd,hr⟩
    rw [hp,hd,hr]
    exact h

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {κ : Cardinal.{u}} {W A D R T : ZFSet.{u}} {m k : ℕ}

/-- The five free variables are ω, the set of names, A, the test
universe and the candidate truth set. The next variable is the length.
The eleven witnesses are the quotient, its relation, the hull, the
placement relation, the two support relations, the two maps,
the term domain and the equality and membership syntax maps. -/
abbrev StageVars := (Fin 5 ⊕ Fin 1) ⊕ Fin 11

def stageFormula (hκ : κ.IsInaccessible) : language.Formula StageVars :=
  let p (i : Fin 5) : StageVars := .inl (.inl i)
  let l : StageVars := .inl (.inr 0)
  let w (i : Fin 11) : StageVars := .inr i
  let long := (Relations.formula₂ (L := language) Rel.mem (.var l) (.var (p 0))).not
  (checkFormula hκ).relabel ![w 0,w 1,w 2,p 2,w 3,p 4] ⊓
    ((termLawsFormula hκ).relabel ![w 4,w 5,w 6,w 7] ⊓
    ((projectionFormula hκ).relabel ![w 0,w 6] ⊓
    (isoFormula.relabel ![w 0,w 1,w 2,w 7] ⊓
    ((coordinatesFormula hκ).relabel ![l,p 1,w 6,w 7] ⊓
    ((extractFormula hκ).relabel ![p 4,w 8,w 9,w 10,w 6,w 0,w 1] ⊓
    long.imp ((coverFormula hκ).relabel ![p 3,w 3,p 4]))))))

def stageEnv (v : Fin 5 → ↥(V κ)) (l : V κ) (w : Fin 11 → ↥(V κ)) :
    StageVars → ↥(V κ) := Sum.elim (Sum.elim v (fun _ => l)) w

/-- The length and all eleven witnesses are quantified in the pure
membership structure. Only the five fixed parameters remain free. -/
def allLengthsFormula (hκ : κ.IsInaccessible) : language.Formula (Fin 5) :=
  ((ordinalFormula.relabel (fun _ => .inr 0)).imp
    ((stageFormula hκ).iExs (Fin 11))).iAlls (Fin 1)

theorem realize_allLengths (hκ : κ.IsInaccessible) (v : Fin 5 → ↥(V κ)) :
    Holds κ (allLengthsFormula hκ) v ↔
      ∀ l : V κ, Holds κ ordinalFormula ![l] →
        ∃ w, Holds κ (stageFormula hκ) (stageEnv v l w) := by
  let := structureOn ∅ (V κ)
  have h (l : Fin 1 → ↥(V κ)) :
      Sum.elim v l ∘ (fun _ : Fin 1 => .inr (0 : Fin 1)) = ![l 0] := by
    funext i
    rw [Fin.eq_zero i]
    rfl
  simp only [Holds, allLengthsFormula, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_iExs, Formula.realize_relabel, h]
  constructor
  · exact fun H l => H (fun _ => l)
  · intro H l
    have hl : l = fun _ => l 0 := funext fun i => congrArg l (Subsingleton.elim i 0)
    rw [hl]
    exact H (l 0)

private theorem vec2 {I : Type} {X : Type u} (v : I → X) (i0 i1 : I) :
    v ∘ ![i0,i1] = ![v i0,v i1] := by
  rw [funext_iff]
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨rfl,rfl,trivial⟩

private theorem vec3 {I : Type} {X : Type u} (v : I → X) (i0 i1 i2 : I) :
    v ∘ ![i0,i1,i2] = ![v i0,v i1,v i2] := by
  rw [funext_iff]
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨rfl,rfl,rfl,trivial⟩

private theorem vec4 {I : Type} {X : Type u} (v : I → X) (i0 i1 i2 i3 : I) :
    v ∘ ![i0,i1,i2,i3] = ![v i0,v i1,v i2,v i3] := by
  rw [funext_iff]
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

private theorem vec6 {I : Type} {X : Type u} (v : I → X) (i0 i1 i2 i3 i4 i5 : I) :
    v ∘ ![i0,i1,i2,i3,i4,i5] = ![v i0,v i1,v i2,v i3,v i4,v i5] := by
  rw [funext_iff]
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

private theorem vec7 {I : Type} {X : Type u} (v : I → X) (a b c d e f g : I) :
    v ∘ ![a,b,c,d,e,f,g] = ![v a,v b,v c,v d,v e,v f,v g] := by
  rw [funext_iff]
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem realize_stage (hκ : κ.IsInaccessible) (v : Fin 5 → ↥(V κ)) (l : V κ)
    (w : Fin 11 → ↥(V κ)) :
    Holds κ (stageFormula hκ) (stageEnv v l w) ↔
      Holds κ (checkFormula hκ) ![w 0,w 1,w 2,v 2,w 3,v 4] ∧
      Holds κ (termLawsFormula hκ) ![w 4,w 5,w 6,w 7] ∧
      Holds κ (projectionFormula hκ) ![w 0,w 6] ∧
      Holds κ isoFormula ![w 0,w 1,w 2,w 7] ∧
      Holds κ (coordinatesFormula hκ) ![l,v 1,w 6,w 7] ∧
      Holds κ (extractFormula hκ) ![v 4,w 8,w 9,w 10,w 6,w 0,w 1] ∧
      (l.val ∉ (v 0).val → Holds κ (coverFormula hκ) ![v 3,w 3,v 4]) := by
  let := structureOn ∅ (V κ)
  simp only [Holds,stageFormula,Formula.realize_inf,Formula.realize_relabel,
    Formula.realize_imp,Formula.realize_not,Formula.realize_rel₂,vec2,vec3,vec4,vec6,vec7]
  rfl

end
end IU.CardinalFoundation.Inside


namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {A : ZFSet.{u}}
  {κ : Cardinal.{u}} {γ a b : Ordinal.{u}} [skolemLanguage.{u}.Structure ↥(level A κ.ord)]
  {E : SourceExpansion skolemLanguage.{u} (level A κ.ord) A level}
  (B : Bank skolemLanguage.{u} (level A κ.ord) (γ + 1).ToType)
  {U : B.Unary A} (laws : HullConclusions E B U)
  (H : LevelObservation level) (hκ : κ.IsInaccessible) (hγ : γ < κ.ord)

def parameters (hA : A ∈ V κ) (S : V κ) : Fin 5 → ↥(V κ) :=
  ![⟨_,omega_mem hκ⟩,
    ⟨_,ord_mem ((Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).add_one_lt hγ)⟩,
    ⟨_,hA⟩, ⟨_,testUniverse_mem hκ hγ⟩, S]

def witnesses (ha : a < κ.ord) : Fin 11 → ↥(V κ) :=
  ![⟨_,qDomain_mem B hκ hγ ha⟩, ⟨_,qRelation_mem B hκ hγ ha⟩,
    ⟨_,small_hull B hκ hγ ha⟩, ⟨_,links_mem B hκ hγ ha⟩,
    ⟨_,prior_mem B hκ hγ ha⟩, ⟨_,moves_mem B hκ hγ ha⟩,
    ⟨_,quotientGraph_mem B hκ hγ ha⟩, ⟨_,collapseGraph_mem B hκ hγ ha⟩,
    ⟨_,termDomain_mem hκ hγ ha⟩, ⟨_,syntaxMap_mem hκ hγ ha equalityTest⟩,
    ⟨_,syntaxMap_mem hκ hγ ha membershipTest⟩]

variable (hA : A ∈ V κ)
include laws

/-- At the actual witnesses all clauses hold, also at length zero. -/
theorem actual_stage (ha : a < κ.ord) :
    Holds κ (stageFormula hκ) (stageEnv (parameters hκ hγ hA ⟨_,testTruth_mem B A hκ hγ⟩)
      ⟨_,ord_mem ha⟩ (witnesses B hκ hγ ha)) := by
  apply (realize_stage hκ _ _ _).mpr
  refine ⟨internal_check B hκ hγ ha hA U E.sep_ok E.witness (laws.2.1 a),
    internal_laws B laws hκ hγ ha, internal_projection B hκ hγ ha,
    internal_iso B hκ hγ ha E.sep_ok, internal_coordinates B laws hκ hγ ha,
    (realize_extract hκ _ _ _ _ _ _ _).mpr (extract_model B hκ hγ ha U E.sep_ok E.witness),?_⟩
  intro hn
  have hl : ω ≤ a := le_of_not_gt fun h => hn (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
  exact ((unique_theory B hκ hγ ha hA U E.sep_ok E.witness (laws.2.1 a) hl
    ⟨_,testTruth_mem B A hκ hγ⟩).mpr rfl).2

/-- For a long enough order the actual witnesses characterize the
theory in both directions, including false tests. -/
theorem actual_stage_iff (ha : a < κ.ord) (hl : ω ≤ a) (S : V κ) :
    Holds κ (stageFormula hκ) (stageEnv (parameters hκ hγ hA S)
      ⟨_,ord_mem ha⟩ (witnesses B hκ hγ ha)) ↔ S.val = testTruth B A := by
  constructor
  · intro h
    obtain ⟨hc,-,-,-,-,-,hv⟩ := (realize_stage hκ _ _ _).mp h
    apply (unique_theory B hκ hγ ha hA U E.sep_ok E.witness (laws.2.1 a) hl S).mp
    exact ⟨hc,hv (fun e => hl.not_gt (Ordinal.toZFSet_mem_toZFSet_iff.mp e))⟩
  · intro e
    rw [show S = ⟨_,testTruth_mem B A hκ hγ⟩ from Subtype.ext e]
    exact actual_stage B laws hκ hγ hA ha

/-- One formula in the literal membership structure. Its quantifier
ranges over all the internal ordinals, and uses a single fixed theory. -/
theorem all_lengths :
    Holds κ (allLengthsFormula hκ) (parameters hκ hγ hA ⟨_,testTruth_mem B A hκ hγ⟩) := by
  apply (realize_allLengths hκ _).mpr
  intro l hl
  obtain ⟨a,⟨ha,he⟩,-⟩ := (internal_ordinal κ l).mp hl
  rw [show l = ⟨_,ord_mem ha⟩ from Subtype.ext he]
  exact ⟨_,actual_stage B laws hκ hγ hA ha⟩

end
end IU.CardinalFoundation.Inside


namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {A : ZFSet.{u}}
  {κ : Cardinal.{u}} {γ a b : Ordinal.{u}} [skolemLanguage.{u}.Structure ↥(level A κ.ord)]
  {E : SourceExpansion skolemLanguage.{u} (level A κ.ord) A level}
  (B : Bank skolemLanguage.{u} (level A κ.ord) (γ + 1).ToType)
  {U : B.Unary A} (laws : HullConclusions E B U)
  (H : LevelObservation level) (hκ : κ.IsInaccessible) (hγ : γ < κ.ord)

theorem iso_unique {d r t g t' g' : V κ} (h : Holds κ isoFormula ![d,r,t,g])
    (h' : Holds κ isoFormula ![d,r,t',g']) : t.val = t'.val ∧ g.val = g'.val := by
  have ht := ZFSet.isTransitive_vonNeumann κ.ord
  obtain ⟨-,ht₁,hg,hf,ho,hi⟩ := (realize_iso ht _ _ _ _).mp h
  obtain ⟨-,ht₂,hg',hf',ho',hi'⟩ := (realize_iso ht _ _ _ _).mp h'
  have f : Transports d r t g := ⟨ht₁,hg,hf,ho,hi⟩
  have f' : Transports d r t' g' := ⟨ht₂,hg',hf',ho',hi'⟩
  obtain ⟨sg,st⟩ := Transports.subsets ht f f'
  obtain ⟨sg',st'⟩ := Transports.subsets ht f' f
  exact ⟨ZFSet.ext fun _ => ⟨fun h => st h,fun h => st' h⟩,
    ZFSet.ext fun _ => ⟨fun h => sg h,fun h => sg' h⟩⟩

include E U in
/-- Fix only the syntax at the given length. For the actual S, any
successful stage witnesses have the original projection, quotient,
membership relation, transitive image and collapse graph. -/
theorem forced_model (hA : A ∈ V κ) (ha : a < κ.ord) (w : Fin 11 → ↥(V κ))
    (hw : Holds κ (stageFormula hκ) (stageEnv (parameters hκ hγ hA ⟨_,testTruth_mem B A hκ hγ⟩)
      ⟨_,ord_mem ha⟩ w))
    (ht : (w 8).val = termDomain a γ)
    (he : (w 9).val = syntaxMap a γ equalityTest)
    (hm : (w 10).val = syntaxMap a γ membershipTest) :
    (w 6).val = quotientGraph B a ∧ (w 0).val = qDomain B a ∧ (w 1).val = qRelation B a ∧
      (w 2).val = B.hull a ∧ (w 7).val = collapseGraph B a := by
  obtain ⟨-,-,-,hi,-,hx,-⟩ := (realize_stage hκ _ _ _).mp hw
  rw [show w 8 = ⟨_,termDomain_mem hκ hγ ha⟩ from Subtype.ext ht,
    show w 9 = ⟨_,syntaxMap_mem hκ hγ ha equalityTest⟩ from Subtype.ext he,
    show w 10 = ⟨_,syntaxMap_mem hκ hγ ha membershipTest⟩ from Subtype.ext hm] at hx
  obtain ⟨ep,ed,er⟩ := (recover_model B hκ hγ ha U E.sep_ok E.witness _ _ _).mp hx
  rw [show w 0 = ⟨_,qDomain_mem B hκ hγ ha⟩ from Subtype.ext ed,
    show w 1 = ⟨_,qRelation_mem B hκ hγ ha⟩ from Subtype.ext er] at hi
  exact ⟨ep,ed,er,iso_unique hi (internal_iso B hκ hγ ha E.sep_ok)⟩

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation.Inside

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {κ : Cardinal.{u}} {W A D R T : ZFSet.{u}} {m k : ℕ}

open Mark Presentation

private theorem vec5 {I : Type} {X : Type u} (v : I → X) (a b c d e : I) :
    v ∘ ![a,b,c,d,e] = ![v a,v b,v c,v d,v e] := by
  rw [funext_iff]
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

/-- The same existentially decoded graph and point feed the root
test and the satisfaction test. The only presentation parameters are
the width, the predicate, and two address graphs depending on width. -/
def markedFormula (hκ : κ.IsInaccessible) : language.Formula (Fin 7) :=
  let p (i : Fin 7) : Fin 7 ⊕ Fin 2 := .inl i
  let d : Fin 7 ⊕ Fin 2 := .inr 0
  let r : Fin 7 ⊕ Fin 2 := .inr 1
  (((trackFormula hκ).relabel ![p 1,p 2,p 3,d,r]) ⊓
    (rootFormula.relabel ![p 0,d,r,p 4] ⊓
    (rootedFormula hκ).relabel ![p 0,d,r,p 5,p 6])).iExs (Fin 2)

theorem realize_marked (hκ : κ.IsInaccessible) (b a g h x t z : V κ) :
    Holds κ (markedFormula hκ) ![b,a,g,h,x,t,z] ↔
      ∃ d r : V κ, Holds κ (trackFormula hκ) ![a,g,h,d,r] ∧
        Holds κ rootFormula ![b,d,r,x] ∧ Holds κ (rootedFormula hκ) ![b,d,r,t,z] := by
  simp only [Holds,markedFormula,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_relabel,vec4,vec5]
  exact ⟨fun ⟨w,hw⟩ => ⟨w 0,w 1,hw⟩,fun ⟨d,r,hw⟩ => ⟨![d,r],hw⟩⟩

variable {γ : Ordinal.{u}} {x : ZFSet.{u}}
  (e : γ.ToType ≃ ↥T) (E : γ.ToType → γ.ToType → Prop)
  (he : ∀ i j, E i j ↔ (e i).val ∈ (e j).val)
  (hκ : κ.IsInaccessible) (hγ : γ < κ.ord) (hT : T ∈ V κ) (ht : T.IsTransitive)
  (r : γ.ToType) (hx : x ∈ T) (hr : (e r).val = x)
  (hA : A ∈ V κ) (ha : A = ordinalTrack E r)

def markedInputs (y : V κ) (hD : D ∈ V κ) (φ : language.BoundedFormula (Fin m) k)
    (v : Fin m → ↥D) (w : Fin k → ↥D) : Fin 7 → ↥(V κ) :=
  ![⟨_,ord_mem hγ⟩, ⟨_,hA⟩, ⟨_,edgeAddresses_mem hκ hγ⟩, ⟨_,rootAddresses_mem hκ hγ⟩,
    y, ⟨_,hD⟩, ⟨_,row_mem φ v w hκ hD⟩]

include e he hT ht hx hr ha

theorem marked_satisfaction (y : V κ) (hD : D ∈ V κ)
    (φ : language.BoundedFormula (Fin m) k) (v : Fin m → ↥D) (w : Fin k → ↥D) :
    Holds κ (markedFormula hκ) (markedInputs hκ hγ hA y hD φ v w) ↔
      y.val = x ∧ @BoundedFormula.Realize language _ (structureOn x D) _ _ φ v w := by
  have h := (ordinal_decode e E he hκ hγ hT ht r hx hr).2.2
  rw [markedInputs,realize_marked,← h y,← rooted_satisfaction e E he hκ hγ hT ht r hx hr hD]
  constructor
  · rintro ⟨d,i,hm,hdi⟩
    obtain ⟨hd,hi⟩ := (realize_track hκ hγ E r hA ha d i).mp hm
    have ed : d = ⟨_,ordRelation_mem hκ hγ E⟩ := Subtype.ext hd
    have ei : i = ⟨_,position_mem hγ r⟩ := Subtype.ext hi
    rw [ed,ei] at hdi
    exact hdi
  · exact fun hz => ⟨_,_,(realize_track hκ hγ E r hA ha ⟨_,ordRelation_mem hκ hγ E⟩
      ⟨_,position_mem hγ r⟩).mpr ⟨rfl,rfl⟩,hz⟩

theorem marked_parameter (y : V κ) (φ : language.Formula (Fin m)) (j : Fin m → γ.ToType) :
    Holds κ (markedFormula hκ) (markedInputs hκ hγ hA y hT φ (e ∘ j) default) ↔
      y.val = x ∧ @Formula.Realize language _ (ordinalStructure E r) _ φ j :=
  (marked_satisfaction e E he hκ hγ hT ht r hx hr hA ha y hT φ (e ∘ j) default).trans
    (and_congr_right' (parameter_transfer e E he r hr φ j))

end
end IU.CardinalFoundation.Inside

namespace IU.CardinalFoundation

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms Mark Presentation Inside
open scoped Ordinal Cardinal
universe u
noncomputable section

/-- Internal membership tests for every set presentation. The observation
equations and the two indicated definitions on the source are the hierarchy
interface. The tests are proved on the actual witnesses. This does not
identify arbitrary witnesses to the existential formula with Skolem hulls,
or identify the hulls for a marked ordinal track with levels for x. -/
theorem IUActualIndiscernibleInternalTests
    {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {κ : Cardinal.{u}}
    (H : LevelObservation level) (hκ : κ.IsInaccessible)
    (good : ∀ D ⊆ κ.ord.toZFSet, Good level D κ.ord) (x : V κ) :
    ∃ (T : ZFSet.{u}) (hT : T ∈ V κ), T.IsTransitive ∧ x.val ∈ T ∧
      (∀ S : ZFSet.{u}, S.IsTransitive → x.val ∈ S → T ⊆ S) ∧
      ∃ (γ : Ordinal.{u}) (hg : γ < κ.ord), γ = T.card.ord ∧
      ∃ (e : γ.ToType ≃ ↥T) (r : γ.ToType) (D : γ.ToType → γ.ToType → Prop),
        (e r).val = x.val ∧ (∀ i j, D i j ↔ (e i).val ∈ (e j).val) ∧
        Holds κ wfFormula ![⟨_,ord_mem hg⟩, ⟨_,ordRelation_mem hκ hg D⟩] ∧
        (∀ y : V κ, Holds κ rootFormula
          ![⟨_,ord_mem hg⟩, ⟨_,ordRelation_mem hκ hg D⟩, ⟨_,position_mem hg r⟩, y] ↔ y = x) ∧
      ∃ (A : ZFSet.{u}) (δ : Ordinal.{u}) (hδ : δ < κ.ord) (hA : A ∈ V κ),
        A = ordinalTrack D r ∧ δ = tag (γ * γ) γ ∧ A ⊆ δ.toZFSet ∧
        (∀ (y : V κ) (m : ℕ) (φ : language.Formula (Fin m)) (j : Fin m → γ.ToType),
          Holds κ (markedFormula hκ) (markedInputs hκ hg hA y hT φ (e ∘ j) default) ↔
            y = x ∧ @Formula.Realize language _ (ordinalStructure D r) _ φ j) ∧
        (∀ (Y : ZFSet.{u}) (hy : Y ∈ V κ) (m k : ℕ) (φ : language.BoundedFormula (Fin m) k)
          (v : Fin m → ↥Y) (w : Fin k → ↥Y),
          Holds κ (markedFormula hκ) (markedInputs hκ hg hA x hy φ v w) ↔
            @BoundedFormula.Realize language _ (structureOn x.val Y) _ _ φ v w) ∧
        (∃ p, EarlyPoints level A δ κ.ord p) ∧
        (LevelGraph level A (level A κ.ord) → DefinableOrder A (level A κ.ord) →
          ∃ F : Selectors A (level A κ.ord), let := F.interpret
          ∃ (E : SourceExpansion skolemLanguage (level A κ.ord) A level)
            (B : Bank skolemLanguage (level A κ.ord) (δ+1).ToType) (U : B.Unary A),
            HullConclusions E B U ∧
            (∀ a i j, (pairIndex i j).toZFSet ∈ U.predImage a ↔ (e i).val ∈ (e j).val) ∧
            (∀ a (i : γ.ToType), (tag (γ * γ) i).toZFSet ∈ U.predImage a ↔ i = r) ∧
            ∃ S : V κ, S.val = testTruth B A ∧
              Holds κ (allLengthsFormula hκ) (parameters hκ hδ hA S) ∧
              ∀ (a : Ordinal.{u}) (ha : a < κ.ord),
                hullStages B a ∈ V κ ∧
                Holds κ (stageFormula hκ) (stageEnv (parameters hκ hδ hA S)
                  ⟨_,ord_mem ha⟩ (witnesses B hκ hδ ha)) ∧
                (∀ w : Fin 11 → ↥(V κ),
                  Holds κ (stageFormula hκ) (stageEnv (parameters hκ hδ hA S) ⟨_,ord_mem ha⟩ w) →
                  (w 8).val = termDomain a δ → (w 9).val = syntaxMap a δ equalityTest →
                  (w 10).val = syntaxMap a δ membershipTest →
                  (w 6).val = quotientGraph B a ∧ (w 0).val = qDomain B a ∧
                  (w 1).val = qRelation B a ∧ (w 2).val = B.hull a ∧
                  (w 7).val = collapseGraph B a) ∧
                (ω ≤ a → ∀ Z : V κ, Holds κ (stageFormula hκ)
                  (stageEnv (parameters hκ hδ hA Z) ⟨_,ord_mem ha⟩ (witnesses B hκ hδ ha)) ↔
                    Z = S) ∧
                ∀ (m k : ℕ) (φ : language.BoundedFormula (Fin m) k)
                  (v : Fin m → ↥(B.hull a)) (w : Fin k → ↥(B.hull a)),
                  Holds κ (markedFormula hκ)
                    (markedInputs hκ hg hA x (small_hull B hκ hδ ha) φ v w) ↔
                  @BoundedFormula.Realize language _ (structureOn x.val (B.hull a)) _ _ φ v w) := by
  obtain ⟨T,hT,ht,hm,hl,γ,hg,hw,e,r,D,hr,hd,_,_,A,δ,htrack,heq,hδ,hb,hA,_,_,early,finish⟩ :=
    IUActualIndiscernibleCodedHulls H hκ good x.property
  have dec := ordinal_decode e D hd hκ hg hT ht r hm hr
  have read (Y : ZFSet.{u}) (hy : Y ∈ V κ) (m k : ℕ) (φ : language.BoundedFormula (Fin m) k)
      (v : Fin m → ↥Y) (w : Fin k → ↥Y) :
      Holds κ (markedFormula hκ) (markedInputs hκ hg hA x hy φ v w) ↔
        @BoundedFormula.Realize language _ (structureOn x.val Y) _ _ φ v w :=
    (marked_satisfaction e D hd hκ hg hT ht r hm hr hA htrack x hy φ v w).trans
      (and_iff_right rfl)
  refine ⟨T,hT,ht,hm,hl,γ,hg,hw,e,r,D,hr,hd,dec.1,?_,A,δ,hδ,hA,htrack,heq,hb,?_,
    read,early,?_⟩
  · exact fun y => (dec.2.2 y).trans Subtype.ext_iff.symm
  · exact fun y _ φ j => (marked_parameter e D hd hκ hg hT ht r hm hr hA htrack y φ j).trans
      (and_congr_left' Subtype.ext_iff.symm)
  · intro hgraph horder
    obtain ⟨F,more⟩ := finish hgraph horder
    let := F.interpret
    obtain ⟨E,B,U,laws,edges,root⟩ := more
    refine ⟨F,E,B,U,laws,edges,root,⟨_,testTruth_mem B A hκ hδ⟩,rfl,
      all_lengths B laws hκ hδ hA,?_⟩
    intro a ha
    exact ⟨hullStages_mem B laws H hκ ha,actual_stage B laws hκ hδ hA ha,
      forced_model (E := E) (U := U) B hκ hδ hA ha,
      fun h Z => (actual_stage_iff B laws hκ hδ hA ha h Z).trans
        ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩,
      read _ (small_hull B hκ hδ ha)⟩

end
end IU.CardinalFoundation


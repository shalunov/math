import IUCore

/-!
# Internal reals and the restricted interpretation of Borel codes

Every graph is encoded as an actual ZF set of ordered pairs. Recursion on
the code tree computes subsets of the reals of E. Induction proves agreement
with external Borel evaluation, only on the reals of E.
-/
noncomputable section
namespace IU1082
open IUActualGroundForcing ZFSet
open InvariantsUniversality.JPCube (Cantor)
open scoped Classical

namespace Square
variable {E : ZFSet.{0}}

abbrev X (E : ZFSet.{0}) := {x : Cantor // real x ∈ E}
abbrev Points (E : ZFSet.{0}) := X E × X E

def encode (p : Points E) := pair (real p.1.val) (real p.2.val)

theorem encode_injective : Function.Injective (encode (E := E)) := by
  intro p q h
  obtain ⟨h₁,h₂⟩ := ZFSet.pair_injective h
  exact Prod.ext (Subtype.ext (real_injective h₁)) (Subtype.ext (real_injective h₂))

def subset (A : Points E → Bool) : ZFSet.{0} :=
  ZFSet.range fun p : {p // A p = true} => encode p.val

theorem mem_subset (p : Points E) (A : Points E → Bool) :
    encode p ∈ subset A ↔ A p = true := by
  rw [subset, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨q,hq⟩,he⟩
    exact encode_injective he ▸ hq
  · exact fun h => ⟨⟨p,h⟩,rfl⟩

/-- Internal power set of the square, in external coordinates. -/
abbrev Family (E : ZFSet.{0}) := {A : Points E → Bool // subset A ∈ E}

def opGraph (G : Family E → Family E) : ZFSet.{0} :=
  ZFSet.range fun A : Family E => pair (subset A.val) (subset (G A).val)

/-- There is an internal graph with this action on all internal subsets. -/
def Operator (E : ZFSet.{0}) (F : (Points E → Bool) → Points E → Bool) : Prop :=
  ∃ G : Family E → Family E, opGraph G ∈ E ∧ ∀ A, (G A).val = F A.val

/-- The graph is restricted to internal inputs. No full external function
is required to be a member of the transitive set. -/
def restricted (E : ZFSet.{0}) (f : Cantor → Cantor) : ZFSet.{0} :=
  ZFSet.range fun x : X E => pair (real x.val) (real (f x.val))

def Internal (E : ZFSet.{0}) (f : Cantor → Cantor) : Prop :=
  (∀ x : X E, real (f x.val) ∈ E) ∧ restricted E f ∈ E

def lift {f : Cantor → Cantor} (h : Internal E f) (p : Points E) : Points E :=
  (⟨f p.1.val,h.1 p.1⟩, ⟨f p.2.val,h.1 p.2⟩)

/-- The real domain of the transitive set, with literal ZF elements. -/
def reals (E : ZFSet.{0}) := ZFSet.range fun x : X E => real x.val

theorem mem_reals (x : X E) : real x.val ∈ reals E :=
  ZFSet.mem_range.2 ⟨x,rfl⟩

/-- The operations for internal Borel recursion are relative complement
and union over the actual naturals, with the indicated coordinate tests. -/
def trace (E : ZFSet.{0}) : Code → ZFSet.{0}
  | .bit n => ZFSet.sep (fun x => nat n ∈ x) (reals E)
  | .neg a => ZFSet.sep (fun x => x ∉ trace E a) (reals E)
  | .join a => ZFSet.sUnion (ZFSet.range (fun n => trace E (a n)))

theorem mem_trace (x : X E) (a : Code) :
    real x.val ∈ trace E a ↔ x.val ∈ a.denote := by
  induction a with
  | bit n =>
    rw [trace, ZFSet.mem_sep, and_iff_right (mem_reals x), mem_real]
    rfl
  | neg a ih =>
    rw [trace, ZFSet.mem_sep, and_iff_right (mem_reals x), ih]
    rfl
  | join a ih =>
    rw [trace, ZFSet.mem_sUnion]
    change _ ↔ x.val ∈ ⋃ n, (a n).denote
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨u,hu,h⟩
      obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hu
      exact ⟨n,(ih n).mp h⟩
    · rintro ⟨n,h⟩
      exact ⟨_, ZFSet.mem_range.2 ⟨n,rfl⟩, (ih n).mpr h⟩

end Square

open Square

/-- Raw well-founded recursion equations on a family of subcodes. The
field for a countable union follows a literal graph of pairs indexed by ω. -/
structure TraceGraph (E F : ZFSet.{0}) : Prop where
  atom : ∀ n y, pair (nat n) y ∈ F →
    y = ZFSet.sep (fun x => nat n ∈ x) (reals E)
  neg : ∀ t y, pair (pair (nat 0) t) y ∈ F →
    ∃ z, pair t z ∈ F ∧ y = ZFSet.sep (fun x => x ∉ z) (reals E)
  join : ∀ g y, pair (pair (nat 1) g) y ∈ F →
    ∃ u : ℕ → ZFSet.{0}, (∀ n, ∃ t, pair (nat n) t ∈ g ∧ pair t (u n) ∈ F) ∧
      y = ZFSet.sUnion (ZFSet.range u)

/-- Outputs at every genuine code are uniquely determined by the equations. -/
theorem TraceGraph.agree {E F : ZFSet.{0}} (T : TraceGraph E F)
    (c : Code) (y : ZFSet.{0}) (h : pair c.raw y ∈ F) : y = trace E c := by
  induction c generalizing y with
  | bit n => exact T.atom n y h
  | neg a ih =>
    obtain ⟨z,hz,rfl⟩ := T.neg a.raw y h
    rw [trace, ih _ hz]
  | join a ih =>
    obtain ⟨u,hu,rfl⟩ := T.join (graph fun n => (a n).raw) y h
    have he : u = (fun n => trace E (a n)) := by
      funext n
      obtain ⟨t,ht,he⟩ := hu n
      exact ih n _ ((mem_graph _ _ _).mp ht ▸ he)
    rw [trace, he]

/-- Three instances of internal recursion and separation. Recursion computes
a sequence of subsets of the internal real domain. Separation takes vertical
sections of a sequence of sets, and replacement forms their restricted graph. -/
structure TraceFragment (E : ZFSet.{0}) : Prop where
  recursion : ∀ c : ℕ → Code, graph (fun n => (c n).raw) ∈ E →
    ∃ F ∈ E, TraceGraph E F ∧ ∃ u : ℕ → ZFSet.{0}, graph u ∈ E ∧
      ∀ n, pair (c n).raw (u n) ∈ F
  sectionAt : ∀ u : ℕ → ZFSet.{0}, graph u ∈ E → ∀ a ∈ E,
    real (fun n => decide (a ∈ u n)) ∈ E
  sections : ∀ u : ℕ → ZFSet.{0}, graph u ∈ E →
    restricted E (fun x n => decide (real x ∈ u n)) ∈ E

/-- Evaluate on all internal inputs, including nongeneric intermediate reals. -/
theorem TraceFragment.evaluate {E : ZFSet.{0}} (H : TraceFragment E)
    (c : ℕ → Code) (hc : graph (fun n => (c n).raw) ∈ E) :
    Internal E (fun x n => decide (x ∈ (c n).denote)) := by
  let u (n : ℕ) := trace E (c n)
  obtain ⟨_,_,T,v,hv,roots⟩ := H.recursion c hc
  have hu : graph u ∈ E := by
    have eq : v = u := funext fun n => T.agree _ _ (roots n)
    exact eq ▸ hv
  have he (x : X E) :
      (fun n => decide (x.val ∈ (c n).denote)) =
      (fun n => decide (real x.val ∈ u n)) := by
    funext n
    simp only [u, mem_trace]
  constructor
  · intro x
    dsimp only
    rw [he x]
    exact H.sectionAt u hu _ x.property
  · have eq :
        restricted E (fun x n => decide (x ∈ (c n).denote)) =
        restricted E (fun x n => decide (real x ∈ u n)) := by
      unfold restricted
      exact congrArg ZFSet.range (funext fun x => congrArg (fun t => pair (real x.val) (real t)) (he x))
    rw [eq]
    exact H.sections u hu

end IU1082

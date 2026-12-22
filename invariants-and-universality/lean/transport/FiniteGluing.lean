module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Basic.Finite.Sum

@[expose] public section

open Set Function

namespace InvariantsUniversality.HKLTerminal

abbrev Baire := ℕ → ℕ
abbrev Prefix (n : ℕ) := Fin n → ℕ

/-- A length-n binary word stored in snoc order. -/
def Word : ℕ → Type
  | 0 => Unit
  | n+1 => Word n × Bool

/-- An edge wire at level n is a tail of length < n. A new wire has empty
tail; an old wire is inherited by appending the same last bit on both ends. -/
def Wire : ℕ → Type
  | 0 => Empty
  | n+1 => Unit ⊕ (Wire n × Bool)

def snoc {n : ℕ} (w : Word n) (i : Bool) : Word (n+1) := (w,i)
def root (n : ℕ) : Wire (n+1) := Sum.inl ()
def extendWire {n : ℕ} (u : Wire n) (i : Bool) : Wire (n+1) := Sum.inr (u,i)

def birth : (n : ℕ) → Wire n → ℕ
  | 0, w => w.elim
  | n+1, Sum.inl _ => n
  | n+1, Sum.inr (w,_) => birth n w

instance wordFinite (n : ℕ) : Finite (Word n) := by
  induction n with
  | zero => change Finite Unit; infer_instance
  | succ n ih => change Finite (Word n × Bool); infer_instance

instance wireFinite (n : ℕ) : Finite (Wire n) := by
  induction n with
  | zero => change Finite Empty; infer_instance
  | succ n ih => change Finite (Unit ⊕ (Wire n × Bool)); infer_instance

/-- Miller's row ports at each birth level and exact Baire-space decoders.
At even births the two words are the same and code an edge of G; at odd
births they may differ and code an edge of E. The gluing below works for the
given decoder at each birth, with no analytic or surjectivity assumption. -/
structure Diagram (X : Type*) where
  head : (n : ℕ) → Bool → Word n
  point : Baire → X
  edge : ℕ → Baire → X × X

def ports {X : Type*} (D : Diagram X) : (n : ℕ) → Wire n → Word n × Word n
  | 0, w => w.elim
  | n+1, Sum.inl _ => (snoc (D.head n false) false, snoc (D.head n true) true)
  | n+1, Sum.inr (w,i) =>
      (snoc (ports D n w).1 i, snoc (ports D n w).2 i)

/-- Finite global approximation: every vertex and every wire has a
finite Baire prefix of length equal to the stage. -/
structure Global (n : ℕ) where
  vertex : Word n → Prefix n
  wire : Wire n → Prefix n

instance globalCountable (n : ℕ) : Countable (Global n) :=
  (show Injective (fun p : Global n => (p.vertex,p.wire)) from
    fun _ _ h => congrArg (fun q => (Global.mk q.1 q.2 : Global n)) h).countable

/-- A one-step extension must keep every old prefix in BOTH children, for
both vertices and inherited wire witnesses. The new wire has no old prefix. -/
def OneStep {n : ℕ} (p : Global n) (q : Global (n+1)) : Prop :=
  (∀ s i (j : Fin n), q.vertex (snoc s i) j.castSucc = p.vertex s j) ∧
  (∀ w i (j : Fin n), q.wire (extendWire w i) j.castSucc = p.wire w j)

/-- A local approximation has full streams and satisfies every hard edge
equation, rather than only finite or approximate comparisons in X. -/
structure Local {X : Type*} (D : Diagram X) (n : ℕ) where
  vertex : Word n → Baire
  wire : Wire n → Baire
  edge_eq : ∀ w, D.edge (birth n w) (wire w) =
    (D.point (vertex (ports D n w).1),D.point (vertex (ports D n w).2))

def Local.toGlobal {X : Type*} {D : Diagram X} {n : ℕ} (L : Local D n) : Global n :=
  ⟨fun s j => L.vertex s j.val,fun w j => L.wire w j.val⟩

structure Admissible {X : Type*} {D : Diagram X} {n : ℕ}
    (p : Global n) (F : Setoid X) (Y : Set X) (l : Local D n) : Prop where
  vertexPrefix : ∀ s (j : Fin n), l.vertex s j.val = p.vertex s j
  wirePrefix : ∀ w (j : Fin n), l.wire w j.val = p.wire w j
  oneClass : ∀ s t, F (D.point (l.vertex s)) (D.point (l.vertex t))
  live : ∀ s, D.point (l.vertex s) ∈ Y

/-- Literally empty of compatible local approximations over every
one-step extension, as in Miller's definition of terminality. -/
def Terminal {X : Type*} (D : Diagram X) {n : ℕ}
    (p : Global n) (F : Setoid X) (Y : Set X) : Prop :=
  ∀ q : Global (n+1), OneStep p q → ∀ l : Local D (n+1), ¬ Admissible q F Y l

def HeadSet {X : Type*} (D : Diagram X) {n : ℕ} (p : Global n)
    (F : Setoid X) (Y : Set X) (i : Bool) : Set X :=
  {x | ∃ l : Local D n, Admissible p F Y l ∧ D.point (l.vertex (D.head n i)) = x}

/-- One synchronized gluing step: keep each child local array intact,
and insert precisely one witness for the new birth edge. -/
def glue {X : Type*} {D : Diagram X} {n : ℕ} (L : Bool → Local D n) (z : Baire)
    (hz : D.edge n z =
      (D.point ((L false).vertex (D.head n false)),D.point ((L true).vertex (D.head n true)))) :
    Local D (n+1) where
  vertex w := (L w.2).vertex w.1
  wire u := match u with
    | Sum.inl _ => z
    | Sum.inr (w,i) => (L i).wire w
  edge_eq := by
    intro w
    change Unit ⊕ (Wire n × Bool) at w
    rcases w with e | ⟨w,i⟩
    · cases e
      exact hz
    · exact (L i).edge_eq w

/-- The exact synchronized one-step gluing used in both Miller Lemma 6 and
Lemma 8. No matching values beyond the old finite prefixes are required. -/
theorem exists_synchronized_oneStep
    {X : Type*} {D : Diagram X} {n : ℕ} {p : Global n} {F : Setoid X} {Y : Set X}
    (L : Bool → Local D n) (hL : ∀ i, Admissible p F Y (L i)) (z : Baire)
    (hz : D.edge n z =
      (D.point ((L false).vertex (D.head n false)),D.point ((L true).vertex (D.head n true))))
    (hF : F (D.point ((L false).vertex (D.head n false))) (D.point ((L true).vertex (D.head n true)))) :
    ∃ (q : Global (n+1)) (l : Local D (n+1)), OneStep p q ∧ Admissible q F Y l ∧
      (∀ s i, l.vertex (snoc s i) = (L i).vertex s) ∧
      (∀ w i, l.wire (extendWire w i) = (L i).wire w) ∧ l.wire (root n) = z := by
  let l := glue L z hz
  refine ⟨l.toGlobal,l,?_,?_,?_,?_,?_⟩
  · exact ⟨fun s i j => (hL i).vertexPrefix s j,
      fun w i j => (hL i).wirePrefix w j⟩
  · refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_,?_⟩
    · intro s t
      change Word n × Bool at s t
      obtain ⟨s,i⟩ := s
      obtain ⟨t,j⟩ := t
      cases i <;> cases j
      · exact (hL false).oneClass s t
      · exact F.trans ((hL false).oneClass s (D.head n false))
          (F.trans hF ((hL true).oneClass (D.head n true) t))
      · exact F.trans ((hL true).oneClass s (D.head n true))
          (F.trans (F.symm hF) ((hL false).oneClass (D.head n false) t))
      · exact (hL true).oneClass s t
    · intro s
      change Word n × Bool at s
      exact (hL s.2).live s.1
  · intro s i
    rfl
  · intro w i
    rfl
  · rfl

end InvariantsUniversality.HKLTerminal

end


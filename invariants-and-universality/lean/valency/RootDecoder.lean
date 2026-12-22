module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
Private Edition VII formalization, first rooted unsubdivided lower readout.
The local decoder places no global valency bound on its ambient host.
-/

@[expose] public section

universe u
open scoped Cardinal

namespace IU.Root

variable {V W : Type u}

/-- Cardinal valency, without the locally finite assumption of `SimpleGraph.degree`. -/
def valency (G : SimpleGraph V) (v : V) : Cardinal.{u} :=
  Cardinal.mk (G.neighborSet v)

/-- Exact ambient valency, not equality with the number of neighbors inside the image. -/
def PreservesValency (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) : Prop :=
  ∀ x, valency G x = valency H (f x)

/-- The stronger local coverage property, kept separate from cardinal equality. -/
def FillsStar (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) (x : V) : Prop :=
  f '' G.neighborSet x = H.neighborSet (f x)

/-- Candidate hubs of the required ambient degree, indexed by actual root neighbors. -/
def RootFiber (H : SimpleGraph W) (v : W) (b : Cardinal.{u}) :=
  {a : H.neighborSet v // valency H a.1 = b}

/-- A decoded vertex has a hub tag and a neighbor other than the proposed root. -/
def RootVertex (H : SimpleGraph W) (v : W) (b : Cardinal.{u}) :=
  {p : W × W // H.Adj v p.1 ∧ valency H p.1 = b ∧ H.Adj p.1 p.2 ∧ p.2 ≠ v}

/-- Tagged disjoint union of the induced neighborhoods, with the chosen root removed. -/
def rootDecode (H : SimpleGraph W) (v : W) (b : Cardinal.{u}) :
    SimpleGraph (RootVertex H v b) where
  Adj p q := p.1.1 = q.1.1 ∧ H.Adj p.1.2 q.1.2
  symm.symm := by
    intro p q h
    exact ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl := by
    intro p h
    exact H.loopless.irrefl p.1.2 h.2

theorem mk_rootVertex_le (H : SimpleGraph W) (v : W) (b : Cardinal.{u})
    (hb : ℵ₀ ≤ b) (hv : valency H v ≤ b) :
    Cardinal.mk (RootVertex H v b) ≤ b := by
  let g : RootVertex H v b → (Σ a : RootFiber H v b, H.neighborSet a.1.1) :=
    fun p => ⟨⟨⟨p.1.1, p.2.1⟩, p.2.2.1⟩, ⟨p.1.2, p.2.2.2.1⟩⟩
  have hg : Function.Injective g := by
    intro p q hpq
    apply Subtype.ext
    exact congrArg (fun x => (x.1.1.1, x.2.1)) hpq
  have ha : Cardinal.mk (RootFiber H v b) ≤ b :=
    (Cardinal.mk_subtype_le _).trans hv
  calc
    Cardinal.mk (RootVertex H v b) ≤
        Cardinal.mk (Σ a : RootFiber H v b, H.neighborSet a.1.1) :=
      Cardinal.mk_le_of_injective hg
    _ = Cardinal.mk (RootFiber H v b) * b := by
      rw [Cardinal.mk_sigma]
      have heq :
          (fun a : RootFiber H v b => Cardinal.mk (H.neighborSet a.1.1)) =
            (fun _ : RootFiber H v b => b) := funext fun a => a.2
      rw [heq, Cardinal.sum_const']
    _ ≤ b * b := by
      gcongr
    _ = b := by
      rw [Cardinal.mul_eq_max hb hb, max_self]

/-- Recover the original induced coordinate from one actual root and hub in any host. -/
def intoRootDecode (G : SimpleGraph V) (H : SimpleGraph W) (f : G ↪g H)
    (v a : W) (b : Cardinal.{u}) (hva : H.Adj v a) (ha : valency H a = b)
    (hne : ∀ x, f x ≠ v) (han : ∀ x, H.Adj a (f x)) : G ↪g rootDecode H v b where
  toFun x := ⟨(a, f x), hva, ha, han x, hne x⟩
  inj' := by
    intro x y h
    exact f.injective (congrArg (fun p : RootVertex H v b => p.1.2) h)
  map_rel_iff' := by
    intro x y
    change (a = a ∧ H.Adj (f x) (f y)) ↔ G.Adj x y
    simpa only [true_and, eq_self] using f.map_adj_iff (v := x) (w := y)

#print axioms mk_rootVertex_le
#print axioms intoRootDecode

end IU.Root

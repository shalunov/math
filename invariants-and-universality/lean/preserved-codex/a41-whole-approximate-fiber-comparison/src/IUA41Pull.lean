import IUA41Gap

noncomputable section
open Filter Topology
open scoped RealInnerProductSpace
namespace IUA41

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I J : Type} [AddCommGroup I] [AddCommGroup J] [Fintype I] [Fintype J]

/-- A family of involutions of the base space. Our operators will be
pullbacks, so composition is written in the corresponding order. -/
structure Family (I X : Type) [AddCommGroup I] where
  move : I → X → X
  zero : ∀ x, move 0 x = x
  plus : ∀ i j x, move (i+j) x = move j (move i x)
  inv : ∀ i x, move i (move i x) = x

variable {X : Type}

structure Exchange (A : Family I X) (B : Family J X) where
  Z : Family I X
  card : Fintype.card J = 8
  k : J → I → I
  bij : ∀ j, j ≠ 0 → Function.Bijective (k j)
  left : ∀ i r x, Z.move r (A.move i x) = A.move i (Z.move r x)
  right : ∀ j r x, Z.move r (B.move j x) = B.move j (Z.move r x)
  exch : ∀ i j x, B.move j (A.move i x) = A.move i (B.move j (Z.move (k j i) x))

/-- A concrete pullback law on a collection of admissible transformations.
The application constructs it from counting measure on the incidence space. -/
structure Pull (X E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  ok : (X → X) → Prop
  op : (X → X) → E →ₗᵢ[ℝ] E
  ident : ∀ v, op id v = v
  closed : ∀ {f g}, ok f → ok g → ok (g ∘ f)
  comp : ∀ {f g}, ok f → ok g → ∀ v, op f (op g v) = op (g ∘ f) v

namespace Pull
variable (P : Pull X E) {A : Family I X} {B : Family J X}

def act (A : Family I X) (h : ∀ i, P.ok (A.move i)) : Flips I E where
  op i := P.op (A.move i)
  zero v := by rw [show A.move 0 = id from funext A.zero, P.ident]
  plus i j v := by
    rw [P.comp (h i) (h j), show A.move (i+j) = A.move j ∘ A.move i from funext (A.plus i j)]
  inv i v := by
    rw [P.comp (h i) (h i), show A.move i ∘ A.move i = id from funext (A.inv i), P.ident]

def link (L : Exchange A B) (ha : ∀ i, P.ok (A.move i))
    (hb : ∀ j, P.ok (B.move j)) (hz : ∀ i, P.ok (L.Z.move i)) :
    Link (P.act A ha) (P.act B hb) where
  Z := P.act L.Z hz
  card := L.card
  k := L.k
  onto := L.bij
  left i r v := by
    change P.op _ (P.op _ v) = P.op _ (P.op _ v)
    rw [P.comp (ha i) (hz r), P.comp (hz r) (ha i)]
    exact congrArg (fun f => P.op f v) (funext (L.left i r))
  right j r v := by
    change P.op _ (P.op _ v) = P.op _ (P.op _ v)
    rw [P.comp (hb j) (hz r), P.comp (hz r) (hb j)]
    exact congrArg (fun f => P.op f v) (funext (L.right j r))
  exch i j v := by
    change P.op _ (P.op _ v) = P.op _ (P.op _ (P.op _ v))
    rw [P.comp (ha i) (hb j), P.comp (hb j) (ha i),
      P.comp (hz (L.k j i)) (P.closed (hb j) (ha i))]
    exact congrArg (fun f => P.op f v) (funext (L.exch i j))

/-- Fixedness is stable under words. -/
def locks (v : E) (f : X → X) : Prop := P.ok f ∧ P.op f v = v

theorem chain {v : E} {f g : X → X} (hf : P.locks v f) (hg : P.locks v g) :
    P.locks v (g ∘ f) := by
  refine ⟨P.closed hf.1 hg.1, ?_⟩
  rw [← P.comp hf.1 hg.1, hg.2, hf.2]

end Pull
end IUA41

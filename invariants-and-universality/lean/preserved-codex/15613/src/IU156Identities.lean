module
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Set.Basic

/-! Arbitrary identities of the nonunital languages in Theorem 15.6.1.
The binary symbol is interpreted by multiplication or Lie bracket.
Taking K = Empty removes all scalar symbols in the ring language. -/
@[expose] public section
universe u v
namespace IU.Root.Ch17.JointGroups.Boundary

inductive AdditiveWord (K : Type v) where
  | zero
  | var (i : ℕ)
  | neg (p : AdditiveWord K)
  | add (p q : AdditiveWord K)
  | mul (p q : AdditiveWord K)
  | smul (k : K) (p : AdditiveWord K)

def AdditiveWord.eval {K : Type v} {A : Type u} [AddCommGroup A]
    (f : A → A → A) (s : K → A → A) (x : ℕ → A) : AdditiveWord K → A
  | .zero => 0
  | .var i => x i
  | .neg p => -p.eval f s x
  | .add p q => p.eval f s x + q.eval f s x
  | .mul p q => f (p.eval f s x) (q.eval f s x)
  | .smul k p => s k (p.eval f s x)

def AdditiveModels {K : Type v} {A : Type u} [AddCommGroup A]
    (E : Set (AdditiveWord K × AdditiveWord K)) (f : A → A → A) (s : K → A → A) : Prop :=
  ∀ e ∈ E, ∀ x : ℕ → A, e.1.eval f s x = e.2.eval f s x

theorem AdditiveWord.eval_map {K : Type v} {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    {f : A → A → A} {s : K → A → A} {g : B → B → B} {t : K → B → B}
    (m : A → B) (hz : m 0 = 0) (hn : ∀ a, m (-a) = -m a)
    (ha : ∀ a b, m (a + b) = m a + m b) (hm : ∀ a b, m (f a b) = g (m a) (m b))
    (hs : ∀ k a, m (s k a) = t k (m a)) (x : ℕ → A) (p : AdditiveWord K) :
    m (p.eval f s x) = p.eval g t (m ∘ x) := by
  induction p with
  | zero => exact hz
  | var => rfl
  | neg p ih => rw [eval, eval, hn, ih]
  | add p q ih jh => rw [eval, eval, ha, ih, jh]
  | mul p q ih jh => rw [eval, eval, hm, ih, jh]
  | smul k p ih => rw [eval, eval, hs, ih]

/-- A substructure of a power satisfies each given identity, by evaluation
at each coordinate. No assumption on cardinality is needed here. -/
theorem AdditiveModels.of_coordinates {K : Type v} {A B X : Type u} [AddCommGroup A] [AddCommGroup B]
    {E : Set (AdditiveWord K × AdditiveWord K)}
    {f : A → A → A} {s : K → A → A} {g : B → B → B} {t : K → B → B}
    (h : AdditiveModels E g t)
    (m : A → X → B) (inj : Function.Injective m)
    (hz : ∀ i, m 0 i = 0) (hn : ∀ i a, m (-a) i = -m a i)
    (ha : ∀ i a b, m (a + b) i = m a i + m b i)
    (hm : ∀ i a b, m (f a b) i = g (m a i) (m b i))
    (hs : ∀ i k a, m (s k a) i = t k (m a i)) : AdditiveModels E f s := by
  intro e he x
  apply inj
  funext i
  have hmap := AdditiveWord.eval_map (fun a => m a i) (hz i) (hn i) (ha i) (hm i) (hs i) x
  exact (hmap e.1).trans ((h e he _).trans (hmap e.2).symm)

#print axioms AdditiveModels.of_coordinates
end IU.Root.Ch17.JointGroups.Boundary

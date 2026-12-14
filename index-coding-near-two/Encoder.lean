module

public import Fit
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Zero-error index coding and the vector-linear lower bound. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section
namespace Index
open Module
open scoped Classical
variable {I J A B : Type*} {K X Y E : Type*} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [AddCommGroup E] [Module K E]

structure Graph (I : Type*) where
  knows : I → I → Prop
  symm : ∀ i j, knows i j → knows j i
  irrefl : ∀ i, ¬ knows i i

def Valid (G : Graph I) (C : (I → A) → B) :=
  ∀ i, ∀ x y : I → A, C x = C y → (∀ j, G.knows i j → x j = y j) → x i = y i

namespace Graph
def join (G : Graph I) (H : Graph J) : Graph (I ⊕ J) where
  knows
    | .inl i, .inl j => G.knows i j
    | .inr i, .inr j => H.knows i j
    | _, _ => True
  symm := by
    rintro (i|i) (j|j)
    · exact G.symm i j
    · exact id
    · exact id
    · exact H.symm i j
  irrefl := by
    rintro (i|i)
    · exact G.irrefl i
    · exact H.irrefl i
end Graph

structure Blocks (G : Graph I) (K X E : Type*) [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup E] [Module K E] where
  left : I → (E →ₗ[K] X)
  right : I → (X →ₗ[K] E)
  same : ∀ i, (left i).comp (right i) = LinearMap.id
  kill : ∀ i j, i ≠ j → ¬ G.knows i j → (left i).comp (right j) = 0

lemma linear_factor (f : X →ₗ[K] E) (r : X →ₗ[K] Y)
    (h : ∀ x y, f x = f y → r x = r y) :
    ∃ g : E →ₗ[K] Y, ∀ x, g (f x) = r x := by
  obtain ⟨u,hu⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g,hg⟩ := (r.comp u).exists_extend
  refine ⟨g,fun x => ?_⟩
  have he : g (f x) = r (u (f.rangeRestrict x)) :=
    LinearMap.congr_fun hg (f.rangeRestrict x)
  exact he.trans (h _ _ (congrArg Subtype.val (LinearMap.congr_fun hu (f.rangeRestrict x))))

def erase (G : Graph I) (i : I) : (I → X) →ₗ[K] (I → X) where
  toFun x j := if G.knows i j then 0 else x j
  map_add' x y := by funext j; by_cases h : G.knows i j <;> simp [h]
  map_smul' c x := by funext j; by_cases h : G.knows i j <;> simp [h]

lemma erase_single (G : Graph I) (i j : I) (h : ¬ G.knows i j) (v : X) :
    erase (K:=K) G i (Pi.single j v) = Pi.single j v := by
  funext k
  by_cases he : k = j
  · subst k
    simp [erase,h]
  · simp [erase, he, Pi.single_eq_of_ne he]

theorem linear_blocks (G : Graph I) (C : (I → X) →ₗ[K] E) (hc : Valid G C) :
    Nonempty (Blocks G K X E) := by
  have h (i : I) : ∃ g : E →ₗ[K] X, ∀ x : I → X, g (C (erase (K:=K) G i x)) = x i := by
    apply linear_factor (C.comp (erase G i)) (LinearMap.proj i)
    intro x y he
    have hh := hc i (erase (K:=K) G i x) (erase (K:=K) G i y) he
      (fun j hj => by simp [erase,hj])
    simpa [erase,G.irrefl i] using hh
  choose D hD using h
  refine ⟨⟨D, fun i => C.comp (LinearMap.single K (fun _ : I => X) i),?_,?_⟩⟩
  · intro i
    apply LinearMap.ext
    intro v
    have he := hD i (Pi.single i v)
    rw [erase_single _ _ _ (G.irrefl i), Pi.single_eq_same] at he
    exact he
  · intro i j hij h
    apply LinearMap.ext
    intro v
    have he := hD i (Pi.single j v)
    rw [erase_single _ _ _ h,Pi.single_eq_of_ne hij] at he
    exact he

namespace Blocks
variable {G : Graph I}

def extend (u : Blocks G K X E) (K' : Type*) [Field K'] [Algebra K K'] :
    Blocks G K' (TensorProduct K K' X) (TensorProduct K K' E) where
  left i := (u.left i).baseChange K'
  right j := (u.right j).baseChange K'
  same i := by rw [← LinearMap.baseChange_comp, u.same,LinearMap.baseChange_id]
  kill i j h k := by rw [← LinearMap.baseChange_comp,u.kill i j h k]; simp

def leftSide {H : Graph J} (u : Blocks (G.join H) K X E) : Blocks G K X E where
  left i := u.left (.inl i)
  right j := u.right (.inl j)
  same _ := u.same _
  kill i j h k := u.kill _ _ (fun e => h (Sum.inl.inj e)) k

def rightSide {H : Graph J} (u : Blocks (G.join H) K X E) : Blocks H K X E where
  left i := u.left (.inr i)
  right j := u.right (.inr j)
  same _ := u.same _
  kill i j h k := u.kill _ _ (fun e => h (Sum.inr.inj e)) k

end Blocks
end Index

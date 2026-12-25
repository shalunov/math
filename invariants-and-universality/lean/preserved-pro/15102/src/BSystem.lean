import BSheet
import BHExtend
import BTPower

namespace Blocks
universe u
open scoped Classical
variable {k D B L I : Type u} [Field k] [AddCommGroup D] [Module k D]
  {lie : Bool} {T : Set (Term k × Term k)} {n : ℕ}

def Coherent (P : I → Sheet k D B L) (n : ℕ) : Prop :=
  ∀ i j r, r ≤ n → ∀ v : Fin (r+1) → B × L,
    (∀ t, (v t).1 ∈ (P i).region) → (∀ t, (v t).1 ∈ (P j).region) →
    (P i).entry r v = (P j).entry r v

structure System (P : I → Sheet k D B L) (lie : Bool) (T : Set (Term k × Term k)) (n : ℕ) where
  good : ∀ i, (P i).Good lie T n
  E : Algebra k
  g : B × L → E.V
  model : Models lie T E.op
  gen : Width.AlgGenerates E.op g
  del : Width.BlockDeletes E.op g Prod.fst
  p : ∀ i, E.V →ₗ[k] (P i).U
  mul : ∀ i x y, p i (E.op x y) = (P i).op (p i x) (p i y)
  seed : ∀ i j, p i (g j) = (P i).g j
  sep : ∀ x y, (∀ i s, p i (retain gen del s x) = p i (retain gen del s y)) → x = y

namespace System
variable {P : I → Sheet k D B L}

theorem exists_system (h : ∀ i, (P i).Good lie T n) : Nonempty (System P lie T n) := by
  obtain ⟨E,g,hm,gen,del,p,mul,seed,sep⟩ :=
    product_generated (fun i => (P i).alg) (fun i => (h i).1) (fun i => (P i).g) Prod.fst
  have init (i j) : p i Set.univ (g j) = (P i).g j :=
    (seed i _ j).trans (ite_eq_left (Set.mem_univ _))
  have res (i s x) : p i s x = p i Set.univ (retain gen del s x) := by
    refine gen (fun z => p i s z = p i Set.univ (retain gen del s z)) (by simp) ?_ ?_ ?_ ?_ x
    · intro j
      rw [seed]
      by_cases hj : j.1 ∈ s
      · exact (ite_eq_left hj).trans (by rw [retain_keep gen del s j hj,init])
      · exact (ite_eq_right hj).trans (by rw [retain_kill gen del s j hj,map_zero])
    · intro x y hx hy
      rw [map_add, map_add, map_add, hx, hy]
    · intro a x hx
      rw [map_smul, map_smul, map_smul, hx]
    · intro x y hx hy
      rw [mul, retain_mul, mul, hx, hy]
  exact ⟨⟨h,E,g,hm,gen,del,fun i => p i Set.univ,fun i => mul i Set.univ,init,
    fun x y eq => sep x y fun i s => (res i s x).trans ((eq i s).trans (res i s y).symm)⟩⟩

variable (A : System P lie T n)

theorem onto (i : I) : Function.Surjective (A.p i) := by
  intro y
  refine (A.good i).2.1 (fun z => ∃ x, A.p i x = z) ⟨0,map_zero _⟩
    (fun j => ⟨_,A.seed i j⟩) ?_ ?_ ?_ y
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨_,map_add _ x y⟩
  · rintro r _ ⟨x,rfl⟩
    exact ⟨_,map_smul _ r x⟩
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨_,A.mul i x y⟩

theorem read_word (i : I) (r : ℕ) (v : Fin (r+1) → B × L) :
    (P i).data (A.p i (word A.E.op r (A.g ∘ v))) = (P i).entry r v := by
  rw [map_word _ (A.mul i)]
  have e : A.p i ∘ (A.g ∘ v) = (P i).g ∘ v := funext fun j => A.seed i (v j)
  rw [e]
  rfl
end System
end Blocks

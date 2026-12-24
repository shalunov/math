module
public import SuccessiveRootsDivisibleExact
public import CoordinatePrimePowersExact
public import Mathlib.LinearAlgebra.Multilinear.Curry

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical
open Function SuccessiveRoots Coordinates
noncomputable section
universe u

theorem linearHom_divisible {A D : Type u} [AddCommGroup A] [AddCommGroup D]
    (hA : TorsionFreeByPositive A) (hD : DivisibleAbelian D) :
    DivisibleAbelian (A →ₗ[ℤ] D) := by
  intro m hm f
  let e : A →ₗ[ℤ] A := m • LinearMap.id
  have he : Injective e := hA m hm
  obtain ⟨g,hg⟩ := (divisible_injective hD).out e he f
  refine ⟨g,?_⟩
  ext x
  change m • g x = f x
  have h := hg x
  change g (m • x) = _ at h
  simpa only [map_nsmul] using h

theorem multilinearHom_divisible (n : ℕ) (A : Fin n → Type u)
    [∀ i, AddCommGroup (A i)] {D : Type u} [AddCommGroup D]
    (hA : ∀ i, TorsionFreeByPositive (A i)) (hD : DivisibleAbelian D) :
    DivisibleAbelian (MultilinearMap ℤ A D) := by
  induction n with
  | zero =>
    intro m hm f
    let x : ∀ i, A i := fun i => Fin.elim0 i
    obtain ⟨d,hd⟩ := hD m hm (f x)
    refine ⟨MultilinearMap.constOfIsEmpty ℤ A d,?_⟩
    ext y
    change m • d = f y
    rw [hd,Subsingleton.elim x y]
  | succ n ih =>
    intro m hm f
    obtain ⟨g,hg⟩ := linearHom_divisible (hA 0) (ih (fun i => A i.succ) (fun i => hA i.succ)) m hm
      f.curryLeft
    refine ⟨g.uncurryLeft,?_⟩
    ext x
    have he := DFunLike.congr_fun (DFunLike.congr_fun hg (x 0)) (Fin.tail x)
    change m • g (x 0) (Fin.tail x) = f (Fin.cons (x 0) (Fin.tail x)) at he
    rw [Fin.cons_self_tail] at he
    exact he

def linearToMultilinearFlip {n : ℕ} {A : Fin n → Type u} {X D : Type u}
    [∀ i, AddCommGroup (A i)] [AddCommGroup X] [AddCommGroup D]
    (f : X →ₗ[ℤ] MultilinearMap ℤ A D) : MultilinearMap ℤ A (X →ₗ[ℤ] D) :=
  MultilinearMap.mk'
    (fun z => (AddMonoidHom.mk' (fun x => f x z) (fun x y => by rw [map_add,add_apply])).toIntLinearMap)
    (fun z i a b => by
      apply LinearMap.ext
      intro x
      exact (f x).map_update_add z i a b)
    (fun z i m a => by
      apply LinearMap.ext
      intro x
      exact (f x).map_update_smul z i m a)

def multilinearToLinearFlip {n : ℕ} {A : Fin n → Type u} {X D : Type u}
    [∀ i, AddCommGroup (A i)] [AddCommGroup X] [AddCommGroup D]
    (f : MultilinearMap ℤ A (X →ₗ[ℤ] D)) : X →ₗ[ℤ] MultilinearMap ℤ A D :=
  (AddMonoidHom.mk'
    (fun x => MultilinearMap.mk' (fun z => f z x) (fun z i a b => by
      rw [f.map_update_add,LinearMap.add_apply]) (fun z i m a => by
      rw [f.map_update_smul,LinearMap.smul_apply]))
    (fun x y => by
      apply MultilinearMap.ext
      intro z
      exact map_add (f z) x y)).toIntLinearMap

theorem extend_multilinear_torsionfree (n : ℕ) (A B : Fin n → Type u)
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] {D : Type u} [AddCommGroup D]
    (hA : ∀ i, TorsionFreeByPositive (A i)) (hB : ∀ i, TorsionFreeByPositive (B i))
    (hD : DivisibleAbelian D) (e : ∀ i, A i →ₗ[ℤ] B i) (he : ∀ i, Injective (e i))
    (f : MultilinearMap ℤ A D) :
    ∃ g : MultilinearMap ℤ B D, ∀ x, g (fun i => e i (x i)) = f x := by
  induction n generalizing D with
  | zero =>
    let x : ∀ i, A i := fun i => Fin.elim0 i
    exact ⟨MultilinearMap.constOfIsEmpty ℤ B (f x),fun y => congrArg f (Subsingleton.elim x y)⟩
  | succ n ih =>
    let A' (i : Fin n) := A i.succ
    let B' (i : Fin n) := B i.succ
    have hD' : DivisibleAbelian (MultilinearMap ℤ A' D) :=
      multilinearHom_divisible n A' (fun i => hA i.succ) hD
    obtain ⟨f₁,hf₁⟩ := (divisible_injective hD').out (e 0) (he 0) f.curryLeft
    let D' := B 0 →ₗ[ℤ] D
    have hd : DivisibleAbelian D' := linearHom_divisible (hB 0) hD
    let f₂ : MultilinearMap ℤ A' D' := linearToMultilinearFlip f₁
    obtain ⟨g,hg⟩ := ih A' B' (D:=D') (fun i => hA i.succ) (fun i => hB i.succ)
      hd (fun i => e i.succ) (fun i => he i.succ) f₂
    let G : MultilinearMap ℤ B D := (multilinearToLinearFlip g).uncurryLeft
    refine ⟨G,fun x => ?_⟩
    change g (fun i => e i.succ (x i.succ)) (e 0 (x 0)) = f x
    have hh := DFunLike.congr_fun (hg (Fin.tail x)) (e 0 (x 0))
    change g (fun i => e i.succ (x i.succ)) (e 0 (x 0)) = f₁ (e 0 (x 0)) (Fin.tail x) at hh
    rw [hh,hf₁,MultilinearMap.curryLeft_apply,Fin.cons_self_tail]

end
end InvariantsUniversality.BorelTensors

#print axioms InvariantsUniversality.BorelTensors.extend_multilinear_torsionfree

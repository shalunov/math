module
public import JointGroupsCyclicFormExact
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.LinearAlgebra.Alternating.Basic

@[expose] public section
open scoped DirectSum Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev MultiCyclicAxes {r : ℕ} {I : Fin r → Type u} (n : ∀ i, I i → ℕ) (i : Fin r) :=
  ⨁ j : I i, IntCyclic (n i j)

def multicyclicGenerator {r : ℕ} {I : Fin r → Type u} (n : ∀ i, I i → ℕ)
    (j : ∀ i, I i) : ∀ i, MultiCyclicAxes n i :=
  fun i => DirectSum.of (fun a : I i => IntCyclic (n i a)) (j i) (intCyclicOne (n i (j i)))

theorem multicyclicGenerator_annihilated {r : ℕ} {I : Fin r → Type u} (n : ∀ i, I i → ℕ)
    (j : ∀ i, I i) (i : Fin r) :
    (n i (j i) : ℤ) • multicyclicGenerator n j i = 0 := by
  unfold multicyclicGenerator
  rw [← map_zsmul,intCyclicOne_annihilated,map_zero]

theorem finite_multicyclic_ext {D : Type u} [AddCommGroup D] (r : ℕ)
    (I : Fin r → Type u) (n : ∀ i, I i → ℕ)
    (f g : MultilinearMap ℤ (MultiCyclicAxes n) D)
    (h : ∀ j, f (multicyclicGenerator n j) = g (multicyclicGenerator n j)) :
    f = g := by
  induction r with
  | zero =>
      apply MultilinearMap.ext
      intro m
      have E : m = multicyclicGenerator n (fun i => Fin.elim0 i) := by
        funext i
        exact Fin.elim0 i
      rw [E,h]
  | succ r ih =>
      have h₀ : f.curryLeft.toAddMonoidHom = g.curryLeft.toAddMonoidHom := by
        apply cyclicSum_hom_ext (n 0)
        intro j
        apply ih (fun i => I i.succ) (fun i a => n i.succ a)
        intro k
        have he :
            Fin.cons (DirectSum.of (fun a : I 0 => IntCyclic (n 0 a)) j (intCyclicOne (n 0 j)))
                (multicyclicGenerator (fun i a => n i.succ a) k) =
              multicyclicGenerator n (Fin.cons j k) := by
          funext i
          refine Fin.cases ?_ (fun l => ?_) i
          · rfl
          · rfl
        simpa only [LinearMap.toAddMonoidHom_coe,MultilinearMap.curryLeft_apply,he] using h (Fin.cons j k)
      apply MultilinearMap.ext
      intro m
      have E := DFunLike.congr_fun (DFunLike.congr_fun h₀ (m 0)) (Fin.tail m)
      simpa only [LinearMap.toAddMonoidHom_coe,MultilinearMap.curryLeft_apply,Fin.cons_self_tail] using E

theorem finite_multicyclic_extend {D : Type u} [AddCommGroup D] (r : ℕ)
    (I : Fin r → Type u) (n : ∀ i, I i → ℕ) (d : (∀ i, I i) → D)
    (hd : ∀ j i, (n i (j i) : ℤ) • d j = 0) :
    ∃ f : MultilinearMap ℤ (MultiCyclicAxes n) D,
      ∀ j, f (multicyclicGenerator n j) = d j := by
  induction r with
  | zero =>
      refine ⟨MultilinearMap.mk' (fun _ => d (fun i => Fin.elim0 i))
        (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i),fun j => ?_⟩
      have E : j = (fun i => Fin.elim0 i) := by
        funext i
        exact Fin.elim0 i
      rw [E]
      rfl
  | succ r ih =>
      have ht (j : I 0) : ∃ f : MultilinearMap ℤ (MultiCyclicAxes (fun i a => n i.succ a)) D,
          ∀ k, f (multicyclicGenerator (fun i a => n i.succ a) k) = d (Fin.cons j k) := by
        refine ih (fun i => I i.succ) (fun i a => n i.succ a) (fun k => d (Fin.cons j k)) ?_
        intro a i
        simpa only [Fin.cons_succ] using hd (Fin.cons j a) i.succ
      choose f hf using ht
      have hk (j : I 0) : (n 0 j : ℤ) • f j = 0 := by
        apply finite_multicyclic_ext r (fun i => I i.succ) (fun i a => n i.succ a)
        intro a
        change (n 0 j : ℤ) • f j (multicyclicGenerator (fun i a => n i.succ a) a) = 0
        rw [hf]
        simpa only [Fin.cons_zero] using hd (Fin.cons j a) 0
      let t := DirectSum.toAddMonoid (fun j : I 0 => cyclicLinear (f j) (hk j))
      refine ⟨t.toIntLinearMap.uncurryLeft,fun j => ?_⟩
      rw [LinearMap.uncurryLeft_apply,AddMonoidHom.coe_toIntLinearMap]
      have htail : Fin.tail (multicyclicGenerator n j) =
          multicyclicGenerator (fun i a => n i.succ a) (Fin.tail j) := rfl
      rw [htail]
      change t (DirectSum.of (fun a : I 0 => IntCyclic (n 0 a)) (j 0) (intCyclicOne (n 0 (j 0))))
        (multicyclicGenerator (fun i a => n i.succ a) (Fin.tail j)) = d j
      unfold t
      rw [DirectSum.toAddMonoid_of,cyclicLinear_one,hf,Fin.cons_self_tail]

#print axioms finite_multicyclic_ext
#print axioms finite_multicyclic_extend
end
end IU.Root.Ch17.JointGroups

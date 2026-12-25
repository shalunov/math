import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.Data.Finsupp.ToDFinsupp

/- PID version of the cyclic universal property and the currying proof
   in JointGroupsMultiCyclicExact (shalunov/math, 6fcbf322). -/
open scoped DirectSum Classical Cardinal
universe u
namespace PIDVariant
noncomputable section
variable {R : Type u} [CommRing R]

abbrev Cyc (a : R) := R ⧸ Ideal.span {a}
abbrev CSum {I : Type u} (d : I → R) := ⨁ i, Cyc (d i)
def gen {I : Type u} (d : I → R) (i : I) : CSum d :=
  DirectSum.lof R I (fun i => Cyc (d i)) i 1

theorem cyc_kill (a : R) : a • (1 : Cyc a) = 0 := by
  change a • (Ideal.span {a}).mkQ 1 = _
  rw [← map_smul, smul_eq_mul, mul_one]
  exact Submodule.Quotient.mk_eq_zero _ |>.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem gen_kill {I : Type u} (d : I → R) (i : I) : d i • gen d i = 0 := by
  rw [gen, ← map_smul, cyc_kill, map_zero]

theorem gen_inj {I : Type u} (d : I → R) (h : ∀ i, ¬ IsUnit (d i)) :
    Function.Injective (gen d) := by
  intro i j e
  by_contra hn
  have he := congrArg (fun x : CSum d => x i) e
  simp only [gen, DirectSum.lof_eq_of, DirectSum.of_eq_same,
    DirectSum.of_eq_of_ne j i _ hn] at he
  have hi : (1 : R) ∈ Ideal.span {d i} :=
    (Ideal.Quotient.eq_zero_iff_mem).mp (by rw [map_one]; exact he)
  exact h i (isUnit_iff_dvd_one.mpr (Ideal.mem_span_singleton.mp hi))

section
variable {D : Type u} [AddCommGroup D] [Module R D] {I : Type u}

def cycLinear {a : R} (x : D) (h : a • x = 0) : Cyc a →ₗ[R] D :=
  Submodule.liftQSpanSingleton a (LinearMap.toSpanSingleton R D x) h

theorem cycLinear_one {a : R} (x : D) (h : a • x = 0) : cycLinear x h 1 = x :=
  one_smul R x

def cLift (d : I → R) (x : I → D) (h : ∀ i, d i • x i = 0) : CSum d →ₗ[R] D :=
  DirectSum.toModule R _ _ (fun i => cycLinear (x i) (h i))

@[simp] theorem cLift_gen (d : I → R) (x : I → D) (h : ∀ i, d i • x i = 0) (i : I) :
    cLift d x h (gen d i) = x i := by
  rw [cLift, gen, DirectSum.toModule_lof, cycLinear_one]

theorem cExt (d : I → R) {f g : CSum d →ₗ[R] D}
    (h : ∀ i, f (gen d i) = g (gen d i)) : f = g := by
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro x
  obtain ⟨r,rfl⟩ := (Ideal.span {d i}).mkQ_surjective x
  have he : (Ideal.span {d i}).mkQ r = r • (1 : Cyc (d i)) := by
    change _ = r • (Ideal.span {d i}).mkQ 1
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [he, map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply]
  exact congrArg (r • ·) (h i)
end

abbrev MultiCyclicAxes {r : ℕ} {I : Fin r → Type u} (n : ∀ i, I i → R) (i : Fin r) :=
  ⨁ j : I i, Cyc (n i j)

def multicyclicGenerator {r : ℕ} {I : Fin r → Type u} (n : ∀ i, I i → R)
    (j : ∀ i, I i) : ∀ i, MultiCyclicAxes n i :=
  fun i => DirectSum.lof R _ (fun a : I i => Cyc (n i a)) (j i) (1)

theorem multicyclicGenerator_annihilated {r : ℕ} {I : Fin r → Type u} (n : ∀ i, I i → R)
    (j : ∀ i, I i) (i : Fin r) :
    (n i (j i) : R) • multicyclicGenerator n j i = 0 := by
  unfold multicyclicGenerator
  rw [← map_smul,cyc_kill,map_zero]

theorem finite_multicyclic_ext {D : Type u} [AddCommGroup D] [Module R D] (r : ℕ)
    (I : Fin r → Type u) (n : ∀ i, I i → R)
    (f g : MultilinearMap R (MultiCyclicAxes n) D)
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
      have h₀ : f.curryLeft = g.curryLeft := by
        apply cExt (n 0)
        intro j
        apply ih (fun i => I i.succ) (fun i a => n i.succ a)
        intro k
        have he :
            Fin.cons (DirectSum.lof R _ (fun a : I 0 => Cyc (n 0 a)) j (1))
                (multicyclicGenerator (fun i a => n i.succ a) k) =
              multicyclicGenerator n (Fin.cons j k) := by
          funext i
          refine Fin.cases ?_ (fun l => ?_) i
          · rfl
          · rfl
        simpa only [gen,MultilinearMap.curryLeft_apply,he] using h (Fin.cons j k)
      apply MultilinearMap.ext
      intro m
      have E := DFunLike.congr_fun (DFunLike.congr_fun h₀ (m 0)) (Fin.tail m)
      simpa only [MultilinearMap.curryLeft_apply,Fin.cons_self_tail] using E

theorem finite_multicyclic_extend {D : Type u} [AddCommGroup D] [Module R D] (r : ℕ)
    (I : Fin r → Type u) (n : ∀ i, I i → R) (d : (∀ i, I i) → D)
    (hd : ∀ j i, (n i (j i) : R) • d j = 0) :
    ∃ f : MultilinearMap R (MultiCyclicAxes n) D,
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
      have ht (j : I 0) : ∃ f : MultilinearMap R (MultiCyclicAxes (fun i a => n i.succ a)) D,
          ∀ k, f (multicyclicGenerator (fun i a => n i.succ a) k) = d (Fin.cons j k) := by
        refine ih (fun i => I i.succ) (fun i a => n i.succ a) (fun k => d (Fin.cons j k)) ?_
        intro a i
        simpa only [Fin.cons_succ] using hd (Fin.cons j a) i.succ
      choose f hf using ht
      have hk (j : I 0) : (n 0 j : R) • f j = 0 := by
        apply finite_multicyclic_ext r (fun i => I i.succ) (fun i a => n i.succ a)
        intro a
        change (n 0 j : R) • f j (multicyclicGenerator (fun i a => n i.succ a) a) = 0
        rw [hf]
        simpa only [Fin.cons_zero] using hd (Fin.cons j a) 0
      let t := cLift (n 0) f hk
      refine ⟨t.uncurryLeft,fun j => ?_⟩
      rw [LinearMap.uncurryLeft_apply]
      have htail : Fin.tail (multicyclicGenerator n j) =
          multicyclicGenerator (fun i a => n i.succ a) (Fin.tail j) := rfl
      rw [htail]
      change t (DirectSum.lof R _ (fun a : I 0 => Cyc (n 0 a)) (j 0) (1))
        (multicyclicGenerator (fun i a => n i.succ a) (Fin.tail j)) = d j
      unfold t
      rw [cLift,DirectSum.toModule_lof,cycLinear_one,hf,Fin.cons_self_tail]

#print axioms finite_multicyclic_ext
#print axioms finite_multicyclic_extend
end
end PIDVariant

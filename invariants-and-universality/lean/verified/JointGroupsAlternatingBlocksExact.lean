module
public import JointGroupsGlobalAlternationMultiExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem finite_group_product_card {r : ℕ} {A : Fin r → Type u} {b : Cardinal.{u}}
    (hb : ℵ₀ ≤ b) (h : ∀ i, Cardinal.mk (A i) ≤ b) :
    Cardinal.mk (∀ i, A i) ≤ b := by
  let f (x : ∀ i, A i) (i : Fin r) := toOrdinalSlots (h i) (x i)
  have hf : Function.Injective f := fun _ _ hh =>
    funext (fun i => (toOrdinalSlots (h i)).injective (congrFun hh i))
  apply (Cardinal.mk_le_of_injective hf).trans
  rw [Cardinal.mk_arrow,Cardinal.mk_ord_toType,Cardinal.mk_fin,Cardinal.lift_uzero,Cardinal.lift_natCast]
  exact Cardinal.power_nat_le hb

def multilinearBlockAlternation {r : ℕ} {A : Fin r → Type u} {D : Type u}
    [∀ i, AddCommGroup (A i)] [AddCommGroup D] (t : MultilinearMap ℤ A D) :
    (∀ i, A i) [⋀^Fin r]→ₗ[ℤ] D :=
  (t.compLinearMap fun i => LinearMap.proj i).alternatization

theorem multilinearBlockAlternation_on_axes {r : ℕ} {A : Fin r → Type u} {D : Type u}
    [∀ i, AddCommGroup (A i)] [AddCommGroup D] (t : MultilinearMap ℤ A D)
    (x : ∀ i, A i) :
    multilinearBlockAlternation t (fun i => LinearMap.single ℤ A i (x i)) = t x := by
  unfold multilinearBlockAlternation
  rw [MultilinearMap.alternatization_apply]
  trans Equiv.Perm.sign (1 : Equiv.Perm (Fin r)) •
      ((t.compLinearMap fun i => LinearMap.proj i).domDomCongr 1)
        (fun i => LinearMap.single ℤ A i (x i))
  · apply Finset.sum_eq_single (1 : Equiv.Perm (Fin r))
    · intro σ _ hσ
      obtain ⟨j,hj⟩ : ∃ j, σ j ≠ j := by
        by_contra! h
        exact hσ (Equiv.ext h)
      have hzero : ((t.compLinearMap fun i => LinearMap.proj i).domDomCongr σ)
          (fun i => LinearMap.single ℤ A i (x i)) = 0 := by
        change t (fun i => Pi.single (σ i) (x (σ i)) i) = 0
        exact t.map_coord_zero j (Pi.single_eq_of_ne hj.symm (x (σ j)))
      rw [hzero,smul_zero]
    · simp
  · simp only [map_one,one_smul]
    change t (fun i => Pi.single i (x i) i) = t x
    simp only [Pi.single_eq_same]

theorem multilinearBlockAlternation_map {r : ℕ} {A B : Type u} {V : Fin r → Type u} {D : Type u}
    [AddCommGroup A] [AddCommGroup B] [∀ i, AddCommGroup (V i)] [AddCommGroup D]
    (t : MultilinearMap ℤ (fun _ : Fin r => A) B) (T : MultilinearMap ℤ V D)
    (f : ∀ i, A →ₗ[ℤ] V i) (g : B →ₗ[ℤ] D)
    (h : ∀ x : Fin r → A, T (fun i => f i (x i)) = g (t x)) (x : Fin r → A) :
    multilinearBlockAlternation T (fun j i => f i (x j)) = g (t.alternatization x) := by
  let F : A →ₗ[ℤ] ∀ i, V i := LinearMap.pi f
  have H : (T.compLinearMap fun i => LinearMap.proj i).compLinearMap (fun _ => F) =
      g.compMultilinearMap t := MultilinearMap.ext h
  have hA := congrArg MultilinearMap.alternatization H
  rw [MultilinearMap.alternatization_compLinearMap,LinearMap.compMultilinearMap_alternatization] at hA
  exact DFunLike.congr_fun hA x

#print axioms multilinearBlockAlternation_on_axes
#print axioms multilinearBlockAlternation_map
end
end IU.Root.Ch17.JointGroups

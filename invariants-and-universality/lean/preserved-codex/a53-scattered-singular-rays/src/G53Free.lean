import G53Active
import G53Tail

/-!
The singular orbit is countable but has no isolated points.
For a free action all vertices are active, so the single scattered-set
hypothesis fails at every point. This does not exclude scattered layers.
-/
noncomputable section
namespace G53
open Set
universe u

theorem singular_not_scattered : ¬ Scattered singular := by
  intro h
  obtain ⟨r,hr,U,hU,ru,isol⟩ := h singular (Subset.refl _) ⟨o,1,move_one _⟩
  obtain ⟨n,mem⟩ := cylinder_basis r U ru hU
  obtain ⟨m,hm⟩ := (singular_iff r).mp hr
  let y : Ray := fun i => if i = n then !(r i) else r i
  have hy : y ∈ singular := by
    apply (singular_iff y).mpr
    refine ⟨max m (n+1),?_⟩
    intro i hi
    have l : i ≠ n := by omega
    exact (ite_eq_right l).trans (hm i (by omega))
  have e : pref r n = pref y n := by
    apply (pref_iff r y n).mpr
    intro i hi
    exact (ite_eq_right (Nat.ne_of_lt hi)).symm
  have bad := congrFun (isol y hy (mem y e)) n
  simp only [y,ite_eq_left rfl] at bad
  cases q : r n <;> simp [q] at bad

theorem singular_infinite : singular.Infinite :=
  fun f => singular_not_scattered (countable_scattered (Subset.refl _) f.isClosed f.countable)

theorem K_infinite : (K : Set Γ).Infinite := by
  intro fin
  obtain ⟨D,fD,rep⟩ := cosets
  apply singular_infinite
  apply ((fD.prod fin).image (fun p => move (p.1*p.2) o)).subset
  rintro _ ⟨g,rfl⟩
  obtain ⟨r,hr,e⟩ := rep g
  exact ⟨(r,r⁻¹*g),⟨hr,e⟩,by simp⟩

variable {X : Type u} [MulAction Γ X]

theorem free_active (free : ∀ x : X, Function.Injective fun g : Γ => g • x)
    (x : X) (v : Node) : active x v := by
  intro fin
  have f : {g : Γ | Rigid v g}.Finite :=
    fin.of_finite_image (free x).injOn
  apply K_infinite
  apply (f.image (fun g => sec g v)).subset
  intro k hk
  obtain ⟨g,hg,e⟩ := rigid_realize v k hk
  exact ⟨g,hg,e⟩

theorem free_paths (free : ∀ x : X, Function.Injective fun g : Γ => g • x)
    (x : X) : paths x = univ :=
  eq_univ_of_forall (fun _ _ => free_active free x _)

theorem free_not_scattered (free : ∀ x : X, Function.Injective fun g : Γ => g • x)
    (x : X) : ¬ Scattered (paths x ∩ singular) := by
  rw [free_paths free,univ_inter]
  exact singular_not_scattered

end G53

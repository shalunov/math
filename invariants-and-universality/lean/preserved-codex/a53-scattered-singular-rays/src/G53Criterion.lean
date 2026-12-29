import G53Cut
import G53Inactive
import G53Scope

/-! From supported sections to pointwise exhaustion. No freeness is used. -/
noncomputable section
namespace G53
open Set Weiss
universe u
variable {X : Type u} [MulAction Γ X]

theorem path_sections {A : X → Set Sing} {x : X} (fin : (A x).Finite)
    (m : ℕ) (v : Node) (len : v.length = m) (aV : active x v) :
    ((fun g => sec g v) '' {g | Path (permit A m) x g}).Finite := by
  obtain ⟨T,ft,z,add⟩ := stable_finite _ (signals_finite v fin)
  apply portrait_finite
  apply ft.subset
  rintro _ ⟨_,⟨g,h,rfl⟩,rfl⟩
  change Path (permit A m) x g at h
  change portrait (sec g v) ∈ T
  induction h with
  | nil =>
    have e : portrait (sec 1 v) = 0 := by
      funext w
      simp only [portrait,sec_one,Q_one,Pi.zero_apply]
    rwa [e]
  | @add g s h e ih =>
    by_cases t : s = a
    · rwa [t,portrait_swap]
    rw [portrait_add v g (Or.resolve_left e.1 t)]
    by_cases eq : pref (shift g⁻¹ pole).val v.length = v
    · exact add _ ⟨s,Or.resolve_left e.1 t,_,path_support h e t len aV eq,rfl⟩ _ ih
    · rwa [signal_zero eq,zero_add]

theorem permitted_finite {A : X → Set Sing} (m : ℕ) (x : X) (fin : (A x).Finite) :
    ((fun g : Γ => g • x) '' {g | Path (permit A m) x g}).Finite :=
  endpoints_finite x m _ (path_sections fin m)

variable [MeasurableSpace X] [StandardBorelSpace X]

/-- The auxiliary finite-ray selection criterion, with its printed hypotheses. -/
theorem finite_ray_criterion (act : BorelAction Γ X) (A : ℕ → X → Set Sing)
    (fin : ∀ n x, (A n x).Finite) (mb : ∀ n, BorelFamily (A n))
    (cov : ∀ x s, Gen s → ∃ m, ∀ n ≥ m, A n (s • x) = shift s '' A n x)
    (inc : ∀ x, pole ∈ P x → ∃ m, ∀ n ≥ m, pole ∈ A n x) :
    Hyperfinite (Orbit Γ : X → X → Prop) := by
  have sel : SelectionOn univ A := ⟨fin,mb,fun s hs x _ => cov x s hs,fun x _ => inc x⟩
  exact path_exhaustion act (fun n => permit (A n) n)
    (fun n => permit_borel act (mb n) n) (fun _ _ _ => permit_symm)
    (fun n x => permitted_finite _ _ (fin n x))
    (fun s hs x => permit_eventual sel s hs x (mem_univ x))

theorem finite_ray_criterion_on (act : BorelAction Γ X)
    (U : Set X) (mbU : MeasurableSet U) (inv : ∀ (g : Γ) x, x ∈ U → g • x ∈ U)
    (A : ℕ → X → Set Sing) (sel : SelectionOn U A) : HyperfiniteOn (Orbit Γ) U :=
  path_exhaustion_on act U mbU inv (fun n => permit (A n) n)
    (fun n => permit_borel act (sel.borel n) n) (fun _ _ _ => permit_symm)
    (fun n x => permitted_finite _ _ (sel.finite n x)) (permit_eventual sel)

end G53

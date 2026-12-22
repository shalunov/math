module
public import ExactCurve14
public import ImplicitGate14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Uniform.Exact14
open Geo

/-- The covering witnesses are certified on the *whole* parameter cube,
as required to pull a branch or an implicit height back to the cube. -/
def GuardedCover {n : ℕ} (p r K B : ℕ) (X : Set (Space n)) :=
  ∃ g : Fin K → Space p → Space n, (∀ i j, JetBound r B (fun u => g i u j)) ∧
    ∀ z ∈ X, ∃ i, (∀ u, cube u → g i u ∈ X) ∧ ∃ u, cube u ∧ g i u = z

def liftCell (z : Space 3) (s : ℝ) : Space 2 :=
  ![z 0, (1-s)*z 1+s*z 2]

def swept (X : Set (Space 3)) : Set (Space 2) :=
  {y | ∃ z ∈ X, ∃ v ∈ Ioo (0:ℝ) 1, liftCell z v = y}

/-- A family of synchronized endpoints on a *selected* unary base set. The
open fibre is exact, including the degenerate case where its two walls agree. -/
theorem strip_charts {b : Bool} {I : Type} [Fintype I]
    {f : (I → ℝ) → ℝ → Space 3} {P : (I → ℝ) → ℝ → Prop}
    (u : Scalar b) (hf : Curve b f) (hP : Test b P) {r : ℕ} (hr : 0 < r) :
    ∃ K B : ℕ, ∀ x, (∀ t, P x t → inBox (f x t)) →
      GuardedCover 2 r K B (swept (Span (f x) (P x))) := by
  obtain ⟨K,hK⟩ := uniform_curves u hf hP r
  obtain ⟨B,hB⟩ := profile_jet hr (speed 3)
  refine ⟨K,2*B,?_⟩
  intro x hb
  obtain ⟨D,hD⟩ := hK x hb
  let c := fun (i : Fin K) (p : Space 1) (j : Fin 3) => (D i).val j 0 ((p 0)^r)
  have hc (i j) : JetBound r B (fun p => c i p j) := hB _ ((D i).property j)
  let g := fun (i : Fin K) (p : Space 2) => liftCell (c i (fun _ => p 0)) (p 1)
  refine ⟨g,?_,?_⟩
  · intro i j
    fin_cases j
    · exact (pull0_jet (hc i 0)).mono (by omega)
    exact band_jet (hc i 1) (hc i 2)
  rintro y ⟨z,hz,v,hv,rfl⟩
  obtain ⟨i,t,ht,he,hin⟩ := hD z hz
  refine ⟨i,?_,?_⟩
  · intro p hp
    exact ⟨_,hin _ (pow_open hr (hp 0)),p 1,hp 1,rfl⟩
  obtain ⟨s,hs,es⟩ := power_onto hr ht
  let q : Space 2 := ![s,v]
  have hq : cube q := by intro j; fin_cases j <;> first | exact hs | exact hv
  have eqc : c i (fun _ => q 0) = z := by
    funext j
    change (D i).val j 0 (s^r) = z j
    rw [es]; exact he j
  exact ⟨q,hq,by change liftCell (c i (fun _ => q 0)) v = liftCell z v; rw [eqc]⟩

/-- Merge cells without losing the whole-cube image certificate. -/
theorem gather {J : Type} [Fintype J] {p r B n : ℕ} {num : J → ℕ}
    (S : J → Set (Space n)) {X : Set (Space n)}
    (h : ∀ i, GuardedCover p r (num i) B (S i)) (hsub : ∀ i, S i ⊆ X)
    (hc : ∀ z ∈ X, ∃ i, z ∈ S i) :
    GuardedCover p r (Fintype.card (Σ i, Fin (num i))) B X := by
  classical
  choose f hg he using h
  let e := Fintype.equivFin (Σ i, Fin (num i))
  refine ⟨fun i => f (e.symm i).1 (e.symm i).2, fun i => hg _ _,?_⟩
  intro z hz
  obtain ⟨i,hi⟩ := hc _ hz
  obtain ⟨k,hin,t,ht,et⟩ := he i _ hi
  refine ⟨e ⟨i,k⟩,?_,t,ht,?_⟩
  · intro q hq
    have usew (w : Σ i, Fin (num i)) (hw : w = ⟨i,k⟩) : f w.1 w.2 q ∈ X := by
      subst w; exact hsub i (hin q hq)
    exact usew _ (e.symm_apply_apply _)
  exact (congrArg (fun w : Σ i, Fin (num i) => f w.1 w.2 t) (e.symm_apply_apply ⟨i,k⟩)).trans et
end EAC.ResultI.Count.HP.Uniform.Exact14
end

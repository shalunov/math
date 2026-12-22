module
public import PreparedClocks14
public import PulledSigns14
public import HorizontalChain14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Uniform.Trace14
open Geo SurfaceCount SurfaceSigns Capture14 Geo.HorizontalChain14

def liftClockBank {b : Bool} (D : Bank b 1 1) : Bank b 2 2 where
  Param := D.Param
  finite := D.finite
  eval := fun x u => ![D.eval x (fun _ => u 0) 0,u 1]
  form := by
    intro j α U x u y hx hu hy
    fin_cases j
    · exact D.form 0 hx (z := fun a _ => u a 0) (fun _ => hu 0) hy
    exact eq (hu 1) hy

def horizontalSet (W : Set (Space 1 → Space 1)) :=
  {g : Space 2 → Space 2 | ∃ X : ℝ → ℝ, scalarClock X ∈ W ∧ g = horizontal X}

theorem horizontal_catalogue {b : Bool} {W : Set (Space 1 → Space 1)} (hw : Catalogue b W) :
    Catalogue b (horizontalSet W) := by
  obtain ⟨N,D,H⟩ := hw
  refine ⟨N,fun i => liftClockBank (D i),?_⟩
  rintro _ ⟨X,hX,rfl⟩
  obtain ⟨i,q,he⟩ := H _ hX
  refine ⟨i,q,?_⟩
  funext u k
  change ![(D i).eval q (fun _ => u 0) 0,u 1] k = ![X (u 0),u 1] k
  rw [he]
  rfl

/-- Composition with no hidden factor of two: this is a horizontal-only
reparametrization of the original coordinate square (not a buffer extension). -/
def Bank.horizontalPre {b n} (F : Bank b 2 n) (D : Bank b 1 1) : Bank b 2 n where
  Param := F.Param ⊕ D.Param
  finite := by let _ := F.finite;let _ := D.finite; infer_instance
  eval := fun q => F.eval (q ∘ Sum.inl) ∘ (liftClockBank D).eval (q ∘ Sum.inr)
  form := by intro j; exact (liftClockBank D).pull_form (f := fun x u => F.eval x u j) (F.form j)

def horizontals {n : ℕ} (M : Set (Space 2 → Space n)) (W : Set (Space 1 → Space 1)) :=
  {g | ∃ f ∈ M, ∃ X : ℝ → ℝ, scalarClock X ∈ W ∧ g = f ∘ horizontal X}

theorem horizontals_catalogue {b n} {M : Set (Space 2 → Space n)} {W : Set (Space 1 → Space 1)}
    (hm : Catalogue b M) (hw : Catalogue b W) : Catalogue b (horizontals M W) := by
  obtain ⟨k,D,hD⟩ := hm
  obtain ⟨l,C,hC⟩ := hw
  let e := Fintype.equivFin (Fin k × Fin l)
  refine ⟨_,fun i => (D (e.symm i).1).horizontalPre (C (e.symm i).2),?_⟩
  rintro _ ⟨f,hf,X,hX,rfl⟩
  obtain ⟨i,p,ep⟩ := hD _ hf
  obtain ⟨j,q,eqc⟩ := hC _ hX
  refine ⟨e (i,j),?_⟩
  have H (v : Fin k × Fin l) (hv : v=(i,j)) : ∃ c, ((D v.1).horizontalPre (C v.2)).eval c = f ∘ horizontal X := by
    subst v
    refine ⟨Sum.elim p q,?_⟩
    change (D i).eval p ∘ (liftClockBank (C j)).eval q = _
    rw [ep]
    funext u a
    change f ![(C j).eval q (fun _ => u 0) 0,u 1] a = _
    rw [eqc]
    rfl
  exact H _ (e.symm_apply_apply _)
end EAC.ResultI.Count.HP.Uniform.Trace14
end

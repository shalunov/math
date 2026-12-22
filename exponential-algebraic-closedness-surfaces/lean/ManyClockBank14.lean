module
public import ManyRowChain14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Geo.ManyRow14
open EAC.ResultI.Count.HP.Uniform Uniform.Trace14 Uniform.Capture14 ManyJet14

def clockBank (D : Bank flag 1 1) (p : ℕ) : Bank flag (p+1) (p+1) where
  Param := D.Param
  finite := D.finite
  eval := fun q => oneClock 0 (fun t => D.eval q (fun _ => t) 0)
  form := by
    intro j α U q z y hq hz hy
    cases j using Fin.cases with
    | zero => simpa only [oneClock,Function.update_self] using D.form 0 hq (z:=fun a _ => z a 0) (fun _ => hz 0) hy
    | succ j => simpa only [oneClock,Function.update_of_ne (Fin.succ_ne_zero j)] using eq (hz j.succ) hy

def beforeClock (F : Bank flag (p+1) n) (D : Bank flag 1 1) : Bank flag (p+1) n where
  Param := F.Param ⊕ D.Param
  finite := by let _ := F.finite;let _ := D.finite;infer_instance
  eval := fun q => F.eval (q ∘ Sum.inl) ∘ (clockBank D p).eval (q ∘ Sum.inr)
  form := by intro j;exact (clockBank D p).pull_form (f:=fun x u => F.eval x u j) (F.form j)
def horizontalSet (M : Set (Space (p+1) → Space n)) (W : Set (Space 1 → Space 1)) :=
  {g | ∃f∈M,∃X : ℝ → ℝ, scalarClock X∈W ∧ g=f∘oneClock 0 X}

theorem catalogue {M : Set (Space (p+1) → Space n)} {W : Set (Space 1 → Space 1)}
    (hm : Catalogue flag M) (hw : Catalogue flag W) : Catalogue flag (horizontalSet M W) := by
  obtain ⟨k,D,hD⟩ := hm
  obtain ⟨l,C,hC⟩ := hw
  let e := Fintype.equivFin (Fin k × Fin l)
  refine ⟨_,fun i => beforeClock (D (e.symm i).1) (C (e.symm i).2),?_⟩
  rintro _ ⟨f,hf,X,hX,rfl⟩
  obtain ⟨i,q,ep⟩ := hD _ hf
  obtain ⟨j,v,eqc⟩ := hC _ hX
  refine ⟨e (i,j),?_⟩
  have H (a : Fin k × Fin l) (hv : a=(i,j)) : ∃ w, (beforeClock (D a.1) (C a.2)).eval w = f ∘ oneClock 0 X := by
    subst a
    refine ⟨Sum.elim q v,?_⟩
    change (D i).eval q ∘ oneClock 0 (fun t => (C j).eval v (fun _ => t) 0) = _
    rw [ep,eqc];rfl
  exact H _ (e.symm_apply_apply _)

end EAC.ResultI.Count.HP.Geo.ManyRow14

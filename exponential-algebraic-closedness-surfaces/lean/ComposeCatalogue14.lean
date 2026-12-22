module
public import VerticalCatalogue14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Uniform.Trace14
open Geo SurfaceCount

def Bank.preTwice {b n} (D : Bank b 2 n) : Bank b 2 n where
  Param := D.Param
  eval := fun q => D.eval q ∘ twiceArg
  finite := D.finite
  form := by
    intro j α U x z y hx hz hy
    exact D.form j hx (fun k => Ruled.mul_term (c 2) (hz k)) hy

def Bank.chain {b n} (D : Bank b 2 n) (E : Bank b 2 2) : Bank b 2 n where
  Param := D.Param ⊕ E.Param
  finite := by let _ := D.finite;let _ := E.finite;infer_instance
  eval := fun q => D.eval (q ∘ Sum.inl) ∘ (twiceArg ∘ E.eval (q ∘ Sum.inr))
  form := by intro j;exact E.pull_form (f := fun x u => D.preTwice.eval x u j) (D.preTwice.form j)

def chained {n} (M : Set (Space 2 → Space n)) (N : Set (Space 2 → Space 2)) :=
  {g | ∃ f ∈ M, ∃ h ∈ N, g = f ∘ (twiceArg ∘ h)}

theorem chain_catalogue {b n} {M : Set (Space 2 → Space n)} {N : Set (Space 2 → Space 2)}
    (hm : Catalogue b M) (hn : Catalogue b N) : Catalogue b (chained M N) := by
  classical
  obtain ⟨k,D,hD⟩ := hm
  obtain ⟨l,E,hE⟩ := hn
  let e := Fintype.equivFin (Fin k × Fin l)
  refine ⟨_,fun i => (D (e.symm i).1).chain (E (e.symm i).2),?_⟩
  rintro _ ⟨g,hg,h,hh,rfl⟩
  obtain ⟨i,p,ep⟩ := hD g hg
  obtain ⟨j,q,eq⟩ := hE h hh
  refine ⟨e (i,j),?_⟩
  have H (a : Fin k × Fin l) (ha : a=(i,j)) : ∃ x, ((D a.1).chain (E a.2)).eval x = g ∘ (twiceArg ∘ h) := by
    subst a
    refine ⟨Sum.elim p q,?_⟩
    change (D i).eval p ∘ (twiceArg ∘ (E j).eval q) = _
    rw [ep,eq]
  exact H _ (e.symm_apply_apply _)
end EAC.ResultI.Count.HP.Uniform.Trace14
end

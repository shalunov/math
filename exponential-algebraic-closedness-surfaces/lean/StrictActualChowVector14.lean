module
public import StrictProjectiveEliminant14
public import StrictChowAction14
@[expose] public section
noncomputable section
open Set Topology MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {n d : ℕ}

/-- One finite nonzero, exact projective Chow bank for the given irreducible affine locus,
in precisely the input format used by the independent upper and lower persistence theorems. -/
theorem actual_chow_vector (Y : Set (Vec n)) (pr : ClosedPrime Y) (low : AtLeast Y id d)
    (upper : ¬AtLeast Y id (d+1)) : ∃m,∃v : HExp (d+1) (n+1) m,∃c : Vec m,
    (∃H,HEval v c H≠0) ∧ projectiveLocus Y ⊆ HSupport v c ∧
    ∀H,HEval v c H=0 ↔ ∃p∈projectiveLocus Y,‖p‖=1 ∧ Through H p := by
  obtain ⟨F,prime,inc⟩:=actual_incidence_polynomial Y pr low upper
  obtain ⟨m,v,c,hc⟩:=chow_encoding (inHyperplaneVars F)
  have e (H : HBlocks (d+1) (n+1)) := (hc H).trans (same_eval _ H)
  refine ⟨m,v,c,?_,fun p hp H h=> (e H).trans ((inc H).mpr ⟨p,hp,h⟩),?_⟩
  · by_contra! gone
    apply prime.ne_zero
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    simpa only [coeff_rows] using (e (planeRows x)).symm.trans (gone (planeRows x))
  · intro H
    rw [e H,inc]
    exact ⟨fun ⟨p,hp,h⟩=>⟨p,hp,projective_norm Y hp,h⟩,fun ⟨p,hp,_,h⟩=>⟨p,hp,h⟩⟩
end EAC.ResultI.Return14
end

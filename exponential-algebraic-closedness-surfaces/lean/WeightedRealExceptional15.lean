module
public import WeightedComponentAction15
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Weighted15
open StrictInitial
variable {n:ℕ}

/-- Only positive REAL dilations need preserve the geometric set:
its complex Zariski closure is invariant under all complex dilations. -/
theorem weighted_hull_action (w:Fin n→ℕ) (S:Set (Vec n))
    (real:∀z∈S,∀t:ℝ,0<t → weightScale w (t:ℂ) z∈S) :
    ∀x∈hull S,∀t:ℂ,weightScale w t x∈hull S := by
  intro x hx t f pf vanish
  have fixed:Poly (fun y:Vec n=>f (weightScale w t y)):=pf.comp _ (fun i=>(Poly.c _).mul (Poly.x i))
  apply hx _ fixed
  intro y hy
  have up:UP (fun s:ℂ=>f (weightScale w s y)):=pf.path _ (fun i=>(UP.x.pow _).mul (UP.c _))
  let a:ℕ→ℂ:=fun m=>((m+1:ℕ):ℂ)
  have ai:Function.Injective a:=by intro i j h;change ((i+1:ℕ):ℂ)=((j+1:ℕ):ℂ) at h;exact Nat.succ_inj.mp (Nat.cast_injective h)
  apply up.ext_on (UP.c 0) (Set.infinite_range_of_injective ai) _ t
  rintro _ ⟨m,rfl⟩
  have h:=real y hy ((m:ℝ)+1) (by positivity)
  apply vanish _;simpa [a] using h

/-- A proper real-dilation invariant exceptional set has finitely many
weighted complex directions under the actual rank-two surface bound. -/
theorem real_exception_finite {Y S:Set (Vec n)} (prime:ClosedPrime Y)
    (dim:¬AtLeast Y id 3) (sub:S⊆Y)
    (f:MvPolynomial (Fin n) ℂ) (van:∀z∈S,MvPolynomial.eval z f=0)
    (non:∃z∈Y,MvPolynomial.eval z f≠0)
    (w:Fin n→ℕ) (pos:∀i,0<w i) (real:∀z∈S,∀t:ℝ,0<t→weightScale w (t:ℂ) z∈S) :
    ∃T:Set (Vec n),T.Finite ∧ (∀z∈T,z∈hull S ∧ z≠0) ∧
      ∀x∈hull S,x≠0 → ∃z∈T,∃t:ℂ,t≠0 ∧ x=weightScale w t z := by
  have sy:hull S⊆Y:=fun z hz=>prime.2.1 z (fun g hg v=>hz _ hg (fun x hx=>v x (sub hx)))
  apply finite_weighted_exception prime dim sy f (fun z hz=>hz _ (poly_eval f) van) non w pos
  exact fun z hz t _=>weighted_hull_action w S real z hz t
end EAC.ResultI.Weighted15
end

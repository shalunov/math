module
public import WeightedExceptionalDirections15
public import WeightedContactPlaces15
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Weighted15
open StrictInitial
variable {n:ℕ} {X Y:Set (Vec n)}

def weightedSat (w:Fin n→ℕ) (X:Set (Vec n)):Set (Vec n):=
  {z|∃x∈X,∃t:ℂ,t≠0 ∧ z=weightScale w t x}

theorem subset_weightedSat (w:Fin n→ℕ) : X⊆weightedSat w X:=by
  intro x hx;refine ⟨x,hx,1,one_ne_zero,?_⟩;funext i;simp [weightScale]

theorem weighted_sat_prime (w:Fin n→ℕ) (pr:ClosedPrime X) : ClosedPrime (hull (weightedSat w X)) := by
  apply hull_prime (pr.1.mono (subset_weightedSat w))
  intro f g hf hg hfg
  have ray {F:Vec n→ℂ} (p:Poly F) (x:Vec n):UP (fun t:ℂ=>F (weightScale w t x)):=
    p.path _ (fun i=>(UP.x.pow (w i)).mul (UP.c (x i)))
  have fixed {F:Vec n→ℂ} (p:Poly F) (t:ℂ):Poly (fun x:Vec n=>F (weightScale w t x)):=
    p.comp _ (fun i=>(Poly.c (t^(w i))).mul (Poly.x i))
  have sep (t:ℂ) (nz:t≠0):=pr.2.2 _ _ (fixed hf t) (fixed hg t)
    (fun x hx=>hfg _ (show weightScale w t x∈weightedSat w X from ⟨x,hx,t,nz,rfl⟩))
  by_cases van:∀x∈weightedSat w X,f x=0
  · exact Or.inl van
  right;push Not at van
  obtain ⟨_,⟨x,hx,t,_,rfl⟩,nx⟩:=van
  rintro _ ⟨y,hy,u,_,rfl⟩
  have d:∀s:ℂ,f (weightScale w s x)*g (weightScale w s y)=0:=by
    apply ((ray hf x).mul (ray hg y)).cofinite (Set.finite_singleton (0:ℂ))
    intro s hs
    rcases sep s (by simpa using hs) with h|h
    · exact mul_eq_zero.mpr (Or.inl (h _ hx))
    · exact mul_eq_zero.mpr (Or.inr (h _ hy))
  exact ((UP.product_zero (ray hf x) (ray hg y) d).resolve_left (fun h=>nx (h t))) u

theorem weighted_component_invariant (w:Fin n→ℕ) (closed:hull Y⊆Y)
    (act:∀y∈Y,∀t:ℂ,t≠0→weightScale w t y∈Y) (sub:X⊆Y) (pr:ClosedPrime X)
    (maximal:∀T,X⊆T→T⊆Y→ClosedPrime T→T=X) :
    ∀x∈X,∀t:ℂ,t≠0→weightScale w t x∈X := by
  have sy:weightedSat w X⊆Y:=by rintro _ ⟨x,hx,t,nt,rfl⟩;exact act x (sub hx) t nt
  have hy:hull (weightedSat w X)⊆Y:=fun z hz=>closed (fun f hf van=>hz f hf (fun y yy=>van y (sy yy)))
  have eq:=maximal _ ((subset_weightedSat w).trans (subset_hull _)) hy (weighted_sat_prime w pr)
  intro x hx t nt;rw [←eq];exact subset_hull _ ⟨x,hx,t,nt,rfl⟩

theorem weighted_special_invariant (V:Set (Point n)) (U:Rows n n) (w:Fin n→ℕ) :
    ∀z,weightedLocus V U w 0 z → ∀c:ℂ,c≠0 → weightedLocus V U w 0 (weightScale w c z) := by
  intro z hz c cn f hf van
  let g (e:Option (Fin n)→ℂ) (j:Option (Fin n)):=c^(j.elim 1 w)*e j
  have pg:Poly (fun e=>f (g e)):=hf.comp _ (fun j=>(Poly.c _).mul (Poly.x j))
  have eq (s:ℂ) (x:Vec n):g (deform s (weightedSample U w s x))=
      deform (c*s) (weightedSample U w (c*s) x):=by
    funext j;cases j <;> simp [g,deform,weightedSample,mul_pow,mul_assoc]
  have r:=hz _ pg (fun s ns p hp=>(congrArg f (eq s p.1)).trans (van _ (mul_ne_zero cn ns) p hp))
  convert r using 2
  funext j;cases j <;> simp [g,deform,weightScale]

end EAC.ResultI.Weighted15
end

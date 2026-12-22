module
public import StrictDenseProjection14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial Cardinal
namespace EAC.ResultI.StrictCone
variable {n d : ℕ} {X : Set (Vec n)}

def affineLift (x : Vec n) : Point n := (x,1)

theorem affineLift_poly (i : Coord n) : Poly (fun x : Vec n => coords (affineLift x) i) := by
  cases i with
  | inl j => exact Poly.x _
  | inr j => exact Poly.c _

theorem affineLift_closed (hx : ClosedPrime X) : ClosedG (affineLift '' X) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ i
    exact one_ne_zero
  intro p _ hz
  have eq : p.2 = 1 := funext fun j => sub_eq_zero.mp (hz _
    ((Poly.x (Sum.inr j)).sub (Poly.c 1)) (by rintro _ ⟨x,_,rfl⟩; exact sub_self 1))
  refine ⟨p.1,hx.2.1 _ ?_,Prod.ext rfl eq.symm⟩
  intro f hf he
  exact hz _ (hf.comp (fun (y : Coord n → ℂ) j => y (.inl j)) (fun _ => Poly.x _))
    (by rintro _ ⟨x,xin,rfl⟩; exact he x xin)

theorem affineLift_irred (hx : ClosedPrime X) : Irred (affineLift '' X) := by
  refine ⟨hx.1.image affineLift,?_⟩
  intro f g hf hg he
  have h := hx.2.2 _ _ (hf.comp (fun x => coords (affineLift x)) affineLift_poly)
    (hg.comp (fun x => coords (affineLift x)) affineLift_poly) (fun x hX => he _ ⟨x,hX,rfl⟩)
  exact h.imp (fun z p ⟨x,hx,eq⟩ => eq ▸ z x hx) (fun z p ⟨x,hx,eq⟩ => eq ▸ z x hx)

theorem dense_additive_projection (hx : ClosedPrime X) (A : Rows d n) (dom : Dominant X (addMap A)) :
    Dense (addMap A '' X) := by
  have hdom : Dominant (affineLift '' X) (fun p i => signals p (row (A i))) := by
    intro f hf hz y
    exact dom f hf (fun x xh => hz _ ⟨x,xh,rfl⟩) y
  apply (dense_dominant_signals (affineLift_closed hx) (affineLift_irred hx) _ hdom).mono
  rintro _ ⟨p,⟨x,xh,rfl⟩,rfl⟩
  exact ⟨x,xh,rfl⟩

/-- One affine coordinate over an arbitrary dominant two-row quotient
has a genuine algebraic dependence. It is derived from the geometric
dimension of X, not from a guessed defining presentation. -/
theorem additive_coordinate_equation (hx : ClosedPrime X) (dim : ¬ AtLeast X id 3)
    (A : Rows 2 n) (j : Fin n) :
    ¬ Dominant X (fun x => Fin.cons (x j) (addMap A x)) := by
  let V := affineLift '' X
  have dim' : ¬ AtLeast V Prod.fst 3 := by
    rintro ⟨s,hs⟩
    exact dim ⟨s,fun f hf he => hs f hf (by rintro _ ⟨x,hx,rfl⟩; exact he x hx)⟩
  apply with_generic (affineLift_irred hx)
  intro K _ _ _ q hq
  let F (p : Point n) : Vec 3 := Fin.cons (p.1 j) (addMap A p.1)
  have sub : ran q F ⊆ (geom K).closure (ran q Prod.fst) := by
    rintro _ ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => exact (geom K).subset_closure _ (by simp [geom]) ⟨j,rfl⟩
    | succ i => exact additive_span q A ⟨i,rfl⟩
  have rk := ((geom K).cRk_mono sub).trans (((geom K).cRk_closure _).le.trans (rank_bound (d := 2) hq dim'))
  intro hd
  have fd : AtLeast V F 3 := ⟨Function.Embedding.refl _, fun f hf he =>
    hd f hf (fun x xh => he _ ⟨x,xh,rfl⟩)⟩
  have reg (i : Fin 3) : RegularFn (fun p => F p i) := by
    cases i using Fin.cases with
    | zero => exact signal_regular (raw (.inl j))
    | succ i => exact signal_regular (row (A i))
  have hh : (3:Cardinal) ≤ 2 := (rank_low (affineLift_closed hx) hq reg fd).trans rk
  norm_num at hh

end EAC.ResultI.StrictCone
end

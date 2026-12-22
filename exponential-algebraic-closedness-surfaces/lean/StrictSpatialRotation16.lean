module
public import StrictFourExactSlice16
public import OrdinaryActualGram16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Weighted15.Fan Normal14
variable {n:ℕ}
def spatialAction (S:Set (Vec n))(π:Vec n→Vec 2)(f:Vec n→ℂ)(G:FourField n):ℂ:=
  ∑b,∑l,∑a,∑k,cycleCoeff S π (doubleBank k a emptyRows) (doubleBank l b emptyRows) (fun y=>f y*G k a l b y)
private theorem room_zero (S:Set (Vec n))(π:Vec n→Vec 2)(k a l b:Fin (n+1))(h:Vec (n+1)→ℂ)(t:ℂ)
    (z:k=0 ∨ a=0 ∨ l=0 ∨ b=0):
    roomTrace S π (ixPair k a) (ixPair l b) h t=0:=by
  apply cycleCoeff_constRow;rcases z with rfl|rfl|rfl|rfl
  · exact .inl ⟨0,0,by simp [ixPair,spaceIndex]⟩
  · exact .inl ⟨1,0,by simp [ixPair,spaceIndex]⟩
  · exact .inr ⟨0,0,by simp [ixPair,spaceIndex]⟩
  · exact .inr ⟨1,0,by simp [ixPair,spaceIndex]⟩
theorem room_spatial (S:Set (Vec n))(π:Vec n→Vec 2)(F:FourField (n+1))(f:Vec (n+1)→ℂ)(t:ℂ):
    roomFour S π F f t=spatialAction S π (f∘timePair t) (fun k a l b x=>F k.succ a.succ l.succ b.succ (timePair t x)):=by
  unfold roomFour spatialAction
  simp only [Fin.sum_univ_succ,room_zero _ _ _ _ _ _ _ _ (Or.inl rfl),room_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inl rfl)),room_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))),
    room_zero _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr rfl))),Finset.sum_const_zero,zero_add]
  have eq (k a:Fin n):spaceIndex ∘ ixPair k.succ a.succ=doubleBank k a emptyRows:=by
    funext i;fin_cases i <;>rfl
  simp only [roomTrace,eq,Function.comp_apply];rfl
def quarter (n:ℕ):Vec n≃L[ℂ]Vec n:=coordEquiv (fun _=>Complex.I) (fun _=>Complex.I_ne_zero)
theorem quarter_apply (x:Vec n):quarter n x=Complex.I • x:=rfl
theorem quarter_im (x:Vec n):imRead n (quarter n x)=realVector x:=by
  ext j;change (Complex.I*x j).im=(x j).re;simp [Complex.mul_im]
theorem rotated_minor {S:Set (Vec n)}(cone:∀x∈S,∀c:ℂ,c≠0→c • x∈S)(π:Vec n→L[ℂ]Vec 2)
    (k a l b:Fin n)(h:Vec n→ℂ):
    cycleCoeff S π (doubleBank k a emptyRows) (doubleBank l b emptyRows) h=
    cycleCoeff S π (doubleBank k a emptyRows) (doubleBank l b emptyRows) (h∘quarter n):=by
  have mem (x:Vec n):quarter n x∈S↔x∈S:=by
    refine ⟨fun hx=>?_,fun hx=>cone x hx _ Complex.I_ne_zero⟩
    simpa only [quarter_apply,smul_smul,inv_mul_cancel₀ Complex.I_ne_zero,one_smul] using cone _ hx _ (inv_ne_zero Complex.I_ne_zero)
  have eig (i j:Fin n)(w:Fin 2)(x:Vec n):eval (quarter n x) (doubleBank i j emptyRows w)=Complex.I*eval x (doubleBank i j emptyRows w):=by
    fin_cases w <;>simp [doubleBank,quarter_apply]
  have z:=cycleCoeff_eigen (π:=π) (ρ:=π) (quarter n) (quarter 2) mem (fun x _=>π.map_smul Complex.I x)
    (doubleBank k a emptyRows) (doubleBank l b emptyRows) h (fun _=>Complex.I) (fun _=>Complex.I) (eig k a) (eig l b)
  simpa [Fin.prod_univ_two] using z
end EAC.ResultI.StrictCone.Newton16
end

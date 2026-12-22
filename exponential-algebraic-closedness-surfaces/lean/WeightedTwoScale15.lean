module
public import WeightedCrossingLimits15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Weighted15
variable {ι:Type} [Fintype ι]

/-- Actual two-scale crossing on a curve of the resolved surface. For every
pair of nonzero prescribed leading values, the same choice of independent
residue parameters realizes both on one arc. The speeds, pole orders and
selected slow basis row were chosen BEFORE either prescribed value. -/
theorem crossing_two_scale (l₀ l₁:ℤ) (p₀:0<l₀) (p₁:0<l₁) (a b:ι→ℤ)
    (ha:∀i,a i≤0) (pos:∃i,0<b i) (F : (ℂ × ℂ) → ℂ) (G : ι → (ℂ × ℂ) → ℂ) (c:ℂ) (e:ι→ℂ)
    (fast:SNCOrder F l₀ l₁ c) (slow:∀i,SNCOrder (G i) (a i) (b i) (e i)) :
    ∃ (p q:ℕ) (i:ι) (k l:ℕ), 0<p ∧ 0<q ∧ 0<k ∧ 2*k<l ∧
      (k:ℤ)=(p:ℤ)*a i+(q:ℤ)*b i ∧ (l:ℤ)=(p:ℤ)*l₀+(q:ℤ)*l₁ ∧
      (∀ j,(p:ℤ)*a j+(q:ℤ)*b j≤(k:ℤ)) ∧
      ∀ y:Vec 2,Torus y→∃s:Vec 2,Torus s ∧
        Leading (fun t=>F (covering p q s t)) l (y 0) ∧
        Leading (fun t=>G i (covering p q s t)) k (y 1) := by
  obtain ⟨p,q,i,pp,qq,kp,gap,bound,_,det⟩ := crossing_weights l₀ l₁ p₀ p₁ a b ha pos
  let k : ℤ := (p:ℤ)*a i+(q:ℤ)*b i
  let l : ℤ := (p:ℤ)*l₀+(q:ℤ)*l₁
  have hki : 0<k:=kp
  have hli : 2*k<l:=gap
  have hk : (k.toNat:ℤ)=k := Int.toNat_of_nonneg hki.le
  have hl : (l.toNat:ℤ)=l := Int.toNat_of_nonneg (by omega)
  refine ⟨p,q,i,k.toNat,l.toNat,pp,qq,by omega,by omega,hk,hl,fun j=>(bound j).trans hk.ge,?_⟩
  intro y hy
  let A : Rows 2 2 := ![![-l₀,-l₁],![-a i,-b i]]
  have ai : Indep A := exponent_rows_independent _ _ _ _ (by simpa using det.ne')
  let u : Vec 2 := ![c,e i]
  have tu : Torus u := fun j=>by fin_cases j; exact fast.1; exact (slow i).1
  obtain ⟨s,ts,form⟩ := units_monomials_onto ai tu hy
  have c0 : c*(s 0)^(-l₀)*(s 1)^(-l₁)=y 0 := by
    simpa [u,A,monMap,chi,Fin.prod_univ_two,mul_assoc] using congrFun form 0
  have c1 : e i*(s 0)^(-a i)*(s 1)^(-b i)=y 1 := by
    simpa [u,A,monMap,chi,Fin.prod_univ_two,mul_assoc] using congrFun form 1
  refine ⟨s,ts,?_,?_⟩
  · have h := crossing_order_limit fast pp qq s ts
    rw [c0,show (p:ℤ)*l₀+(q:ℤ)*l₁=(l.toNat:ℤ) from hl.symm] at h
    simpa only [Leading,zpow_natCast] using h
  · have h := crossing_order_limit (slow i) pp qq s ts
    rw [c1,show (p:ℤ)*a i+(q:ℤ)*b i=(k.toNat:ℤ) from hk.symm] at h
    simpa only [Leading,zpow_natCast] using h

end EAC.ResultI.Weighted15
end

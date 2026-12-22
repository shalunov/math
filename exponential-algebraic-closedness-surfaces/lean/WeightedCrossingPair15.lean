module
public import WeightedCrossingOrders15
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Weighted15
variable {n k : ℕ}

/-- Independently prescribed nonzero torus coordinates are all reached by
an integral character matrix of full row rank, with arbitrary nonzero units. -/
theorem units_monomials_onto {A : Rows k n} (ind : Indep A) {c z : Vec k}
    (hc:Torus c) (hz:Torus z) : ∃u:Vec n,Torus u ∧ c*monMap A u=z := by
  let t (i:Fin k) := Complex.log (z i/c i)
  obtain ⟨x,hx⟩ := ind t
  refine ⟨expo x,expo_torus _,funext fun i=>?_⟩
  have h := congrFun hx i
  change lin (A i) x=t i at h
  change c i*chi (A i) (expo x)=z i
  rw [chi_expo,h,show t i=Complex.log (z i/c i) from rfl,Complex.exp_log (div_ne_zero (hz i) (hc i))]
  field_simp [hc i]

theorem exponent_rows_independent (a b c d:ℤ) (det : a*d-b*c≠0) :
    Indep (![![a,b],![c,d]] : Rows 2 2) := by
  intro y
  have nd : (a:ℂ)*d - b*c≠0 := by exact_mod_cast det
  let D : ℂ := a*d-b*c
  let x : Vec 2 := ![(d*y 0-b*y 1)/D,(a*y 1-c*y 0)/D]
  refine ⟨x,funext fun j=>?_⟩
  have first : (a:ℂ)*x 0+b*x 1=y 0 := by
    change (a:ℂ)*((d*y 0-b*y 1)/D)+b*((a*y 1-c*y 0)/D)=y 0
    have hD : D≠0:=nd
    field_simp [hD]; dsimp [D]; ring
  have second : (c:ℂ)*x 0+d*x 1=y 1 := by
    change (c:ℂ)*((d*y 0-b*y 1)/D)+d*((a*y 1-c*y 0)/D)=y 1
    have hD : D≠0:=nd
    field_simp [hD]; dsimp [D]; ring
  fin_cases j
  · simpa [addMap,lin,Fin.sum_univ_two] using first
  · simpa [addMap,lin,Fin.sum_univ_two] using second

theorem dense_full_torus (k:ℕ) : Dense {v : Vec k | Torus v} := by
  apply (dense_pi (α:=fun _:Fin k=>ℂ) univ (s:=fun _=>{(0:ℂ)}ᶜ) (fun _ _=>dense_compl_singleton _)).mono
  intro w hw j
  exact hw j (mem_univ _)

theorem dominant_of_contains_torus {Y : Type} {X : Set Y} {f : Y→Vec k}
    (onto : ∀ y:Vec k,Torus y→∃p∈X,f p=y) : Dominant X f := by
  intro g poly zero x
  have ct : Continuous g := by
    clear zero
    induction poly with
    | c c => exact continuous_const
    | x i => exact continuous_apply _
    | add _ _ ha hb => exact ha.add hb
    | mul _ _ ha hb => exact ha.mul hb
  have test : {v : Vec k | Torus v} ⊆ {v : Vec k | g v=0} := by
    intro v hv
    obtain ⟨u,hu,eq⟩ := onto v hv
    exact eq ▸ zero u hu
  exact (closure_minimal test (isClosed_eq ct continuous_const)) (dense_full_torus k x)

theorem crossing_pair_dominant (l₀ l₁ a b : ℤ) (det:0<l₀*b-l₁*a) (u : Vec 2) (hu:Torus u) :
    Dominant {w : Vec 2 | Torus w} (fun w=>u * monMap (![![-l₀,-l₁],![-a,-b]] : Rows 2 2) w) := by
  apply dominant_of_contains_torus
  have h := exponent_rows_independent (-l₀) (-l₁) (-a) (-b) (by simpa using det.ne')
  exact fun z hz=>units_monomials_onto h hu hz

end EAC.ResultI.Weighted15
end

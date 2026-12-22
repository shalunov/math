module
public import StrictIncidenceRing14
public import StrictRingIncidence14
@[expose] public section
noncomputable section
open Set Filter Metric Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.Return14
variable {n d : ℕ}

theorem coord_place_actual (Y : Set (Vec n)) (pr : ClosedPrime Y) (ω : CoordRing Y →ₐ[ℂ] ℂ) :
    (fun i=>ω (variableAt Y i))∈Y := by
  apply pr.2.1
  intro f pol van
  obtain ⟨P,hP⟩:=as_polynomial pol
  have mem : P∈coordIdeal Y := fun x hx=>by rw [←hP]; exact van x hx
  have eq : (ω.comp (Ideal.Quotient.mkₐ ℂ (coordIdeal Y)))=aeval (fun i=>ω (variableAt Y i)) := by
    ext i; simp [variableAt]
  rw [hP,←aeval_eq_eval,←eq,AlgHom.comp_apply]
  exact (congrArg ω (Ideal.Quotient.eq_zero_iff_mem.mpr mem)).trans (map_zero _)

def planeRows (c : AllPlanes d n → ℂ) (l : Fin (d+1)) : Vec (n+1) :=
  Fin.cons (-c (.inr l)) (fun i=>c (.inl (l,i)))

def affineRay (y : Vec n) : Vec (n+1) := ‖(Fin.cons (α:=fun _ : Fin (n+1)=>ℂ) 1 y)‖⁻¹ • (Fin.cons (α:=fun _ : Fin (n+1)=>ℂ) 1 y)

theorem ray_denom (y : Vec n) : ‖(Fin.cons (α:=fun _ : Fin (n+1)=>ℂ) 1 y)‖≠0 := by
  apply norm_ne_zero_iff.mpr
  intro h
  exact one_ne_zero (congrFun h 0 : (1:ℂ)=0)

theorem ray_norm (y : Vec n) : ‖affineRay y‖=1 := by
  rw [affineRay,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (ray_denom y)]

def projectiveLocus (Y : Set (Vec n)) := closure (affineRay '' Y)

theorem projective_norm (Y : Set (Vec n)) {a : Vec (n+1)} (ha : a∈projectiveLocus Y) : ‖a‖=1 := by
  apply closure_minimal (t:= {a : Vec (n+1) | ‖a‖=1}) _ (isClosed_eq continuous_norm continuous_const) ha
  rintro _ ⟨y,hy,rfl⟩; exact ray_norm y

theorem projective_compact (Y : Set (Vec n)) : IsCompact (projectiveLocus Y) := by
  apply (isCompact_sphere (0:Vec (n+1)) 1).of_isClosed_subset isClosed_closure
  exact fun a ha=>by simpa using projective_norm Y ha

theorem rows_incidence_closed : IsClosed {z : (AllPlanes d n→ℂ) × Vec (n+1) | Through (planeRows z.1) z.2} := by
  rw [show {z : (AllPlanes d n→ℂ) × Vec (n+1) | Through (planeRows z.1) z.2}=
    ⋂l,{z | hdot (planeRows z.1 l) z.2=0} by ext; simp [Through]]
  apply isClosed_iInter
  intro l
  apply isClosed_eq _ continuous_const
  suffices h : Continuous (fun z : (AllPlanes d n→ℂ) × Vec (n+1)=>planeRows z.1 l) from dot_ct.comp (h.prodMk continuous_snd)
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · exact ((continuous_apply (Sum.inr l)).comp continuous_fst).neg
  · exact (continuous_apply (Sum.inl (l,j))).comp continuous_fst

theorem affine_incidence (W : Slope d n→ℂ) (y : Vec n) : Through (planeRows (allObserved W y)) (affineRay y) := by
  intro l
  change ∑i,planeRows (allObserved W y) l i * ((‖(Fin.cons (α:=fun _ : Fin (n+1)=>ℂ) 1 y)‖⁻¹:ℝ) • ((Fin.cons (α:=fun _ : Fin (n+1)=>ℂ) 1 y) i))=0
  simp only [Complex.real_smul,←mul_assoc]
  rw [show (∑i,planeRows (allObserved W y) l i * (↑‖(Fin.cons (α:=fun _ : Fin (n+1)=>ℂ) 1 y)‖⁻¹ :ℂ) * (Fin.cons (α:=fun _ : Fin (n+1)=>ℂ) 1 y) i)=
    (↑‖(Fin.cons (α:=fun _ : Fin (n+1)=>ℂ) 1 y)‖⁻¹ :ℂ)*∑i,planeRows (allObserved W y) l i * (Fin.cons (α:=fun _ : Fin (n+1)=>ℂ) 1 y) i by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring]
  suffices h : (∑i,planeRows (allObserved W y) l i * (Fin.cons (α:=fun _ : Fin (n+1)=>ℂ) 1 y) i)=0 by rw [h,mul_zero]
  rw [Fin.sum_univ_succ]; simp [planeRows,allObserved]

end EAC.ResultI.Return14
end

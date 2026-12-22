module
public import StrictChowPersistence14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Return14
variable {n q m : ℕ}

abbrev ParameterPoly (q : ℕ) := Polynomial (MvPolynomial (Fin q) ℂ)
def evalPair (z : Vec q) (t : ℂ) : ParameterPoly q →+* ℂ := Polynomial.eval₂RingHom (MvPolynomial.eval z) t

theorem evalPair_cont (P : ParameterPoly q) : Continuous (fun u : Vec q × ℂ=>evalPair u.1 u.2 P) := by
  induction P using Polynomial.induction_on' with
  | add p q h₁ h₂ => simpa only [map_add,Pi.add_def] using h₁.add h₂
  | monomial n b =>
    simp only [evalPair,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial]
    exact ((EAC.ResultI.eval_cont b).comp continuous_fst).mul (continuous_snd.pow _)
theorem vanish_factor {G P : ParameterPoly q} {d : ℕ}
    (eq : P=Polynomial.X^d*G) (z : ℂ→Vec q) (ct : ContinuousAt z 0)
    (van : ∀t,evalPair (z t) t P=0) : MvPolynomial.eval (z 0) (G.coeff 0)=0 := by
  have away : ∀ᶠ t in 𝓝[≠] (0:ℂ),evalPair (z t) t G=0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ne : t≠0 := ht
    have out := van t
    rw [eq,map_mul,map_pow,show evalPair (z t) t Polynomial.X=t from Polynomial.eval₂_X _ _] at out
    exact (mul_eq_zero.mp out).resolve_left (pow_ne_zero _ ne)
  have pair : ContinuousAt (fun t : ℂ=>(z t,t)) 0 := ct.prodMk continuousAt_id
  have ctG : ContinuousAt (fun w : Vec q × ℂ=>evalPair w.1 w.2 G) (z 0,0) :=
    (evalPair_cont G).continuousAt
  have cont : ContinuousAt (fun t : ℂ=>evalPair (z t) t G) 0 := ctG.comp (f:=fun t : ℂ=>(z t,t)) pair
  have within : Tendsto (fun t : ℂ=>evalPair (z t) t G) (𝓝[≠] (0:ℂ)) (𝓝 (evalPair (z 0) 0 G)) :=
    cont.tendsto.mono_left nhdsWithin_le_nhds
  have zz : Tendsto (fun t : ℂ=>evalPair (z t) t G) (𝓝[≠] (0:ℂ)) (𝓝 (0:ℂ)) :=
    (tendsto_const_nhds (x:= (0:ℂ))).congr' (away.mono fun _ h=>h.symm)
  exact (Polynomial.eval₂_at_zero (p:=G) (MvPolynomial.eval (z 0))).symm.trans (tendsto_nhds_unique within zz)

/-- Dividing out the common parameter factor detects dominance even for singular families. -/
theorem no_dominant_paths {T : Type} (Y : Set T) (π : T→Vec q) (P : ParameterPoly q) (nz : P≠0)
    (paths : ∀y∈Y,∃z : ℂ→Vec q,ContinuousAt z 0 ∧ z 0=π y ∧ ∀t,evalPair (z t) t P=0) :
    ¬ Dominant Y π := by
  obtain ⟨G,eq,nodvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P nz 0
  simp only [map_zero,sub_zero] at eq nodvd
  have lead : G.coeff 0≠0 := fun h=>nodvd (Polynomial.X_dvd_iff.mpr h)
  have zer (y) (hy : y∈Y) : MvPolynomial.eval (π y) (G.coeff 0)=0 := by
    obtain ⟨z,ct,at0,van⟩:=paths y hy
    rw [←at0]
    exact vanish_factor eq z ct van
  intro dom
  apply lead
  apply MvPolynomial.funext
  intro x
  exact (dom _ (poly_eval (G.coeff 0)) zer x).trans (MvPolynomial.eval x).map_zero.symm

def shade (s : Fin q ↪ Fin (n+1)) (J : HBlocks q (n+1)) (t : ℂ) (l : Fin q) (i : Fin (n+1)) : ℂ :=
  (if i=s l then 1 else 0)+t*(J l i-if i=s l then 1 else 0)
def interceptPath (s : Fin q ↪ Fin (n+1)) (J : HBlocks q (n+1)) (p : Fin (n+1)) (y : Vec (n+1)) (t : ℂ) : Vec q :=
  fun l=> ∑i,if i=p then 0 else shade s J t l i*y i
def varyingPlanes (s : Fin q ↪ Fin (n+1)) (J : HBlocks q (n+1)) (p : Fin (n+1)) (z : Vec q) (t : ℂ) : HBlocks q (n+1) :=
  fun l i=> if i=p then -z l else shade s J t l i

theorem path_value (s : Fin q ↪ Fin (n+1)) (J : HBlocks q (n+1)) (p : Fin (n+1)) (y : Vec (n+1))
    (np : ∀l,s l≠p) (l : Fin q) : interceptPath s J p y 0 l = y (s l) := by
  have h (i : Fin (n+1)) :
      (if i=p then 0 else shade s J 0 l i*y i) = if i=s l then y (s l) else 0 := by
    by_cases e : i=s l <;> by_cases b : i=p <;> simp_all [shade]
  simp [interceptPath,h]
theorem path_through (s : Fin q ↪ Fin (n+1)) (J : HBlocks q (n+1)) (p : Fin (n+1)) (y : Vec (n+1))
    (atp : y p=1) (t : ℂ) : Through (varyingPlanes s J p (interceptPath s J p y t) t) y := by
  intro l
  let z := interceptPath s J p y t
  have eq (i : Fin (n+1)) : varyingPlanes s J p z t l i*y i =
      (if i=p then -z l else 0) + (if i=p then 0 else shade s J t l i*y i) := by
    by_cases e : i=p <;> simp [varyingPlanes,e,atp]
  change ∑i,varyingPlanes s J p z t l i*y i=0
  simp_rw [eq]
  rw [Finset.sum_add_distrib]
  simp [z,interceptPath]

theorem normalized_support (v : HExp q (n+1) m) (c : Vec m) (p : Fin (n+1)) {y : Vec (n+1)}
    (hy : y∈normalizedChart (HSupport v c) p) : y p=1 ∧ y∈HSupport v c := by
  obtain ⟨x,hx,nx,rfl⟩:=hy
  refine ⟨div_self nx,fun H through=>hx H (fun l=>?_ )⟩
  have eq := through l
  simp only [hdot,mul_div_assoc',← Finset.sum_div] at eq
  exact (div_eq_zero_iff.mp eq).resolve_right nx
end EAC.ResultI.Return14
end

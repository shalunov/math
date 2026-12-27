import CountedSquares1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Total
open IU1795.Ordinary.Linear
open IU1795.Ordinary.Scalar
open IU1795.Ordinary.Size
open IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {U P A₁ I δ Z e o Q X : S.{u}}

variable {S₀ F₀ R₀ T₀ Z₀ δ₀ : S.{u}}

variable {L : Line V N X} {ops : Operations L} {R₁ : Rules c W N}
    {x₀ y₀ z₀ : Site W →₀ ℝ}
variable {k : ℕ} {r₁ r₂ : ℝ} {D₁ : Coordinates R₁ ops U}

variable {l : Finset (Site W)} (D₁ : Coordinates R₁ ops U)

theorem numEval (_hv : v ∈ U) (hs : Fourth.Holds d l)
    (eq : s.Equiv (N.tick k)) (r : Numbers s d f) :
    ∃ b : Fin k → Site W,
      (∑ i, D₁.val v (b i) ^ 2) = ∑ i ∈ l, D₁.val v i ^ 2 ∧
      ∀ i, pairSet (N.tick i.val) (rep (b i)) ∈ f := by
  classical
  obtain ⟨b,inj,e,u⟩ := numbering R₁.down hs eq r
  exact ⟨b,by rw [← e,Finset.sum_image inj.injOn],u⟩

theorem readSquares {z₀' : S.{u}} (hv : v ∈ U) (hs : Fourth.Holds d l) (h : Squares ops v d z₀') :
    L.val z₀' = ∑ i ∈ l, D₁.val v i ^ 2 := by
  obtain ⟨s,hs',f,_,r,w⟩ := h
  obtain ⟨k,e⟩ := N.enum _ hs'
  obtain ⟨b,z,u⟩ := numEval D₁ hv hs e r
  rw [← z]
  apply sumOverRead R₁.down e _ w
  rintro i y _ ⟨a,_,t,p,hp,j,d⟩
  have eq := unique r.1.1 t (u i)
  have aW := (PSet.Mem.congr_left eq).mpr (repMem _)
  have read := (coeff D₁ hv aW hp).mp j
  have key := ((ptEq aW (repMem (b i))).mpr eq).trans (ptRep _)
  have mul : L.val y = L.val p * L.val p := ops.mul.2.2 _ _ _ d
  rw [mul,read,key,pow_two]

theorem writeSquares (hv : v ∈ U) (hd : d ∈ V) (hs : Fourth.Holds d l)
    (count : Counted V (N.tick l.card) d) :
    ∃ z ∈ X, Squares ops v d z ∧ L.val z = ∑ i ∈ l, D₁.val v i ^ 2 := by
  obtain ⟨f,hf,r⟩ := count
  obtain ⟨b,z,u⟩ := numEval D₁ hv hs (.refl (N.tick l.card)) r
  have dr : Relation c (Square ops v d f) := fun i w =>
    squareD ops (con c (c.down D₁.inside hv)) (con c hd) (con c hf) i w
  have put (i : Fin l.card) : ∃ y ∈ X, Square ops v d f (N.tick i.val) y ∧ L.val y = D₁.val v (b i) ^ 2 := by
    obtain ⟨a,ha,x⟩ := (D₁.read _ hv).available (b i)
    obtain ⟨y,hy,h,m⟩ := calculate ops.mul ha ha
    refine ⟨_,hy,⟨_,(typed r.1.1 (u i)).2,u i,_,ha,
      (coeff D₁ hv (repMem _) ha).mpr (by rw [ptRep,x]),h⟩,?_⟩
    simpa only [pow_two,x] using m
  obtain ⟨t,ht,g,m⟩ := sumOverWrite ops c R₁.down (.refl _) dr put
  exact ⟨_,ht,⟨_,N.mem _,_,hf,r,g⟩,m.trans z⟩

end IU1795.Ordinary.Total
end

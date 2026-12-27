import ClassPowers1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Banach
open IU1795.Ordinary.Norm
open IU1795.Ordinary.Total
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
variable {p Γ : S.{u}}

open scoped Classical
variable {T₁ ν mapping base test : S.{u}} {l : Digit.{u} k → S.{u}}

open Filter Topology
variable {α : Type (u+2)} [NormedAddCommGroup α] [NormedSpace ℝ α]
  {C₀ Y₀ B₀ : S.{u}}

def CodedClarkson (ops : Operations L) (p U A₁ I h g : S.{u}) :=
  ∀ a ∈ U, ∀ b ∈ U, ∃ l ∈ X, pairSet (rat N ((2:ℚ)⁻¹)) l ∈ ops.rational ∧
    ∃ z d s i j, pairSet b z ∈ I ∧ pairSet (pairSet a b) d ∈ A₁ ∧
      pairSet (pairSet a z) s ∈ A₁ ∧ pairSet (pairSet l d) i ∈ h ∧
      pairSet (pairSet l s) j ∈ h ∧ Comparison ops p g l a b i j

variable (d₁ : Evaluation V N U P e A₁ I Z δ (normAddGroupNorm α))

theorem codedClarkson (ops : Operations L) (hp : p ∈ X) (l : 2 < L.val p)
    (meas : Measured L d₁ g) (act : ActionOn L d₁ h) (law : Law α (L.val p)) :
    CodedClarkson ops p U A₁ I h g := by
  intro a ha b hb
  obtain ⟨m,hm,w⟩ := (ops.fn.2 _ (ratIn N ((2:ℚ)⁻¹))).1
  have half : L.val m = (2:ℝ)⁻¹ := by simpa using ops.atRat _ _ w
  obtain ⟨z,hz,v⟩ := (d₁.neg.2 _ hb).1
  obtain ⟨d,hd,u⟩ := (d₁.sum.2 _ ((prodPair d₁.pairs).mpr ⟨ha,hb⟩)).1
  obtain ⟨s,hs,t⟩ := (d₁.sum.2 _ ((prodPair d₁.pairs).mpr ⟨ha,hz⟩)).1
  obtain ⟨_,_,sq,fn⟩ := act.graph
  obtain ⟨i,hi,r⟩ := (fn.2 _ ((prodPair sq).mpr ⟨hm,hd⟩)).1
  obtain ⟨j,hj,r'⟩ := (fn.2 _ ((prodPair sq).mpr ⟨hm,hs⟩)).1
  obtain ⟨a',ha',xa,ea⟩ := classPower d₁ ops hp l meas ha
  obtain ⟨b',hb',xb,eb⟩ := classPower d₁ ops hp l meas hb
  obtain ⟨i',hi',xi,ei⟩ := classPower d₁ ops hp l meas hi
  obtain ⟨j',hj',xj,ej⟩ := classPower d₁ ops hp l meas hj
  obtain ⟨q,hq,ab,eq⟩ := calculate ops.add ha' hb'
  obtain ⟨y,_,ij,ey⟩ := calculate ops.add hi' hj'
  obtain ⟨k,_,km,ek⟩ := calculate ops.mul hq hm
  refine ⟨_,hm,w,_,_,_,_,_,v,u,t,r,r',_,_,_,_,_,_,_,xa,xb,xi,xj,ab,ij,km,?_⟩
  intro bad
  have l' := ((ops.lt.2 _ _).mp bad).2.2
  apply (not_lt_of_ge (law (d₁.val a) (d₁.val b)))
  simpa only [ek,ey,eq,ea,eb,ei,ej,act.atEdge _ _ _ r,act.atEdge _ _ _ r',
    d₁.addition _ _ _ u,d₁.addition _ _ _ t,d₁.inverse _ _ v,half,sub_eq_add_neg,div_eq_mul_inv]
    using l'

end IU1795.Ordinary.Banach
end

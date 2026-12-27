import RealNormFormula1795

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

variable (D₁ : Coordinates R₁ ops U) {p : S.{u}}

def NormGraph (a g : S.{u}) :=
  g ∈ V ∧ SetFunction U X g ∧
    ∀ v d, pairSet v d ∈ g → L.val d = Linear.length R₁ (L.val a) (D₁.val v)

theorem halfPower (ops : Operations L) (ha : a ∈ X) : ∃ p ∈ X, L.val p = L.val a/2 := by
  obtain ⟨u,hu,w⟩ := (ops.fn.2 _ (ratIn N ((2:ℚ)⁻¹))).1
  have half : L.val u = (2:ℝ)⁻¹ := by simpa using ops.atRat _ _ w
  obtain ⟨p,hp,_,eq⟩ := calculate ops.mul ha hu
  exact ⟨p,hp,eq.trans (by simp only [half,div_eq_mul_inv])⟩

theorem internal_norm_17_9_5 (ha : a ∈ X) (hq : 2 < L.val a) : ∃ g, NormGraph D₁ a g := by
  obtain ⟨p,hp,eq⟩ := halfPower ops ha
  let r := fun (v d : S.{u}) => ∀ i ∈ O, i ∈ d ↔ LowerTest R₁ ops a p v i
  have rel : Relation c r := fun x y => (con c L.omega).all
    (((var c).mem y.wk).bi (lowerTestD R₁ ops ha hp x.wk (var c)))
  have read (v) (hv : v ∈ U) (d) (s : Normalize.sub d O) (h : r v d) :
      Lower N d (Linear.length R₁ (L.val a) (D₁.val v)) :=
    ⟨s,fun i => (h _ (ratIn N i)).trans (lowerTest D₁ ha hp hq eq hv i)⟩
  have det (v) (hv : v ∈ U) (d) (hd : d ∈ X) (h : r v d) :=
    (L.reads _ hd).unique (read _ hv _ (L.reads _ hd).1 h)
  have maps : MapsTo U X r := by
    intro v hv
    obtain ⟨d,hd,u⟩ := separate c L.omega (LowerTest R₁ ops a p v)
      (lowerTestD R₁ ops ha hp (con c (c.down D₁.inside hv)) (var c))
    have h : r v d := fun i hi => (u i).trans (and_iff_right hi)
    have l := read _ hv _ (fun _ z => ((u _).mp z).1) h
    exact ⟨⟨_,(L.all _ hd).mpr ⟨_,l⟩,h⟩,fun _ hx _ hy x y =>
      (L.eq hx hy).mpr ((det _ hv _ hx x).trans (det _ hv _ hy y).symm)⟩
  obtain ⟨g,hg,fn,h⟩ := rel.graph D₁.inside L.inside maps
  exact ⟨_,hg,fn,fun _ _ u => det _ (typed fn u).1 _ (typed fn u).2
    ((h _ (typed fn u).1 _ (typed fn u).2).mp u)⟩

end IU1795.Ordinary.Total
end

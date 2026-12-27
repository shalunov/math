import DyadicValues1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Norm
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

open IU179

abbrev group (R₁ : Rules c W N) (r : ℝ) (h : 2 < r) :=
  realNorm (allowed R₁) (allowedOne R₁) (rate R₁) (fee_pos R₁) r h

abbrev linear (R₁ : Rules c W N) (r : ℝ) (h : 2 < r) :
    letI := group R₁ r h
    NormedSpace ℝ (Site W →₀ ℝ) :=
  realSpace (allowed R₁) (allowedOne R₁) (rate R₁) (fee_pos R₁) r h

variable (D₁ : Coordinates R₁ ops U) (alg : Algebra D₁)

theorem evaluate (q : Thresholds V N Γ) (ha : a ∈ X) (hq : 2 < L.val a) :
    letI := group R₁ (L.val a) hq
    ∃ Z δ, ∃ w : Evaluation V N U alg.square alg.zero alg.plus alg.negative Z δ
        (normAddGroupNorm (Site W →₀ ℝ)), w.val = D₁.val := by
  let _ := group R₁ (L.val a) hq
  obtain ⟨g,hg,fn,read⟩ := internal_norm_17_9_5 D₁ ha hq
  obtain ⟨Z,hZ,h,hh,hn,t⟩ := upperMap c L q
  obtain ⟨f,hf,q₁,l⟩ := chain c alg.squareIn D₁.inside L.inside alg.sub.1 alg.sub.2.1 hg fn
  obtain ⟨δ,hδ,u,r⟩ := chain c alg.squareIn L.inside hZ hf q₁ hh hn
  refine ⟨Z,δ,⟨L.omega,D₁.inside,alg.squareIn,alg.pairs,alg.zeroIn,
    alg.add.1,alg.add.2.1,alg.negIn,alg.neg,hZ,hδ,u,D₁.val,D₁.same,alg.atZero,
    alg.add.2.2,alg.inverse,?_⟩,rfl⟩
  intro x y d e
  obtain ⟨v,hv,s⟩ := (alg.sub.2.1.2 _ (typed u e).1).1
  obtain ⟨z,hz,j⟩ := (fn.2 _ hv).1
  obtain ⟨t',_,k⟩ := (hn.2 _ hz).1
  have eq := unique u e (r _ _ _ (l _ _ _ s j) k)
  have edge := (PSet.Mem.congr_left (pairSet_congr (.refl _) eq)).mpr k
  have z₀ := read _ _ j
  have pos : 0 ≤ L.val z := z₀.symm ▸ IU179.Packing.length_nonneg _ _ _ _ hq _
  have v₀ := t z d edge pos
  have diff : D₁.val v = D₁.val x - D₁.val y := alg.sub.2.2 _ _ _ s
  rw [z₀,diff] at v₀
  exact v₀

end IU1795.Ordinary.Norm
end

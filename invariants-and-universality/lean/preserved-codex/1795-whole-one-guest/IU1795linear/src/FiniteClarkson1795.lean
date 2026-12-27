import ModuleGraphs1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Linear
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

variable (D₁ : Coordinates R₁ ops U)

def length (R₁ : Rules c W N) (p : ℝ) (x : Site W →₀ ℝ) :=
  IU179.Packing.length (allowed R₁) (normAddGroupNorm ℝ) (rate R₁) p x

theorem allowedDown {s t : Finset (Site W)} (sub : s ⊆ t) (q : allowed R₁ t) : allowed R₁ s := by
  obtain ⟨n,hn,d,hd,v,h⟩ := q
  exact ⟨_,hn,_,hd,v,fun i hi => h _ (sub hi)⟩

variable (alg : Algebra D₁)

theorem clarkson {p l : S.{u}} (hp : 2 < L.val p)
    (half : L.val l = (2 : ℝ)⁻¹)
    (u : pairSet (pairSet a b) d ∈ alg.plus) (v : pairSet (pairSet a b) s ∈ alg.minus)
    (z : pairSet (pairSet l d) i ∈ alg.times) (r : pairSet (pairSet l s) j ∈ alg.times) :
    length R₁ (L.val p) (D₁.val i) ^ L.val p + length R₁ (L.val p) (D₁.val j) ^ L.val p ≤
      (length R₁ (L.val p) (D₁.val a) ^ L.val p + length R₁ (L.val p) (D₁.val b) ^ L.val p) / 2 := by
  simp only [alg.scale.2.2 _ _ _ z,alg.scale.2.2 _ _ _ r,alg.add.2.2 _ _ _ u,
    alg.sub.2.2 _ _ _ v,half]
  exact IU179.realClarkson (allowed R₁) (fun _ _ h t => allowedDown h t)
    (allowedOne R₁) (rate R₁) (fee_pos R₁) _ hp (D₁.val a) (D₁.val b)

theorem checkedPairs {p : S.{u}} (hp : 2 < L.val p) (ha : a ∈ U) (hb : b ∈ U) :
    ∃ l ∈ X, L.val l = (2 : ℝ)⁻¹ ∧
    ∃ d s i j, pairSet (pairSet a b) d ∈ alg.plus ∧ pairSet (pairSet a b) s ∈ alg.minus ∧
      pairSet (pairSet l d) i ∈ alg.times ∧ pairSet (pairSet l s) j ∈ alg.times ∧
      length R₁ (L.val p) (D₁.val i) ^ L.val p + length R₁ (L.val p) (D₁.val j) ^ L.val p ≤
        (length R₁ (L.val p) (D₁.val a) ^ L.val p + length R₁ (L.val p) (D₁.val b) ^ L.val p) / 2 := by
  obtain ⟨l,hl,w⟩ := (ops.fn.2 _ (ratIn N ((2:ℚ)⁻¹))).1
  have half : L.val l = (2:ℝ)⁻¹ := by simpa using ops.atRat _ _ w
  have ab := (prodPair alg.pairs).mpr ⟨ha,hb⟩
  obtain ⟨_,hd,u⟩ := (alg.add.2.1.2 _ ab).1
  obtain ⟨_,hs,v⟩ := (alg.sub.2.1.2 _ ab).1
  obtain ⟨_,_,z⟩ := (alg.scale.2.1.2 _ ((prodPair alg.rectangle).mpr ⟨hl,hd⟩)).1
  obtain ⟨_,_,r⟩ := (alg.scale.2.1.2 _ ((prodPair alg.rectangle).mpr ⟨hl,hs⟩)).1
  exact ⟨_,hl,half,_,_,_,_,u,v,z,r,clarkson D₁ alg hp half u v z r⟩

end IU1795.Ordinary.Linear
end

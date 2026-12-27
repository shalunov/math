import RationalApproximation1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Density
open IU1795.Ordinary.Banach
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

open UniformSpace

def Recode (ops : Operations L) (W g v : S.{u}) :=
  (∃ s ∈ V, Normalize.sub s W ∧ FiniteIn V O s ∧ SetFunction s O g) ∧
  ∀ x ∈ W, ∀ y ∈ X, pairSet x y ∈ v ↔
    ∃ i ∈ O, pairSet x i ∈ g ∧ pairSet i y ∈ ops.rational

theorem recodeD (ops : Operations L) (hw : W ∈ V) : Relation c (Recode ops W) :=
  fun g v => (((subD (var c) (con c hw)).and ((finiteD L.omega (var c)).and
    (functionD (var c) (con c L.omega) g.wk))).existsV).and
    ((con c hw).all ((con c L.inside).all
      ((v.wk.wk.edge (var c).wk (var c)).bi
        ((con c L.omega).some ((g.wk.wk.wk.edge (var c).wk.wk (var c)).and
          ((con c ops.rationalIn).edge (var c) (var c).wk))))))

theorem recodeUnique (D₁ : Coordinates R₁ ops U) (hv : v ∈ U) (hw : w ∈ U)
    (u : Recode ops W g v) (t : Recode ops W g w) : v.Equiv w := by
  apply (D₁.same _ hv _ hw).mpr
  ext i
  have same (x) (hx : x ∈ X) := (u.2 _ (repMem i) _ hx).trans (t.2 _ (repMem i) _ hx).symm
  have a := D₁.read _ hv
  have b := D₁.read _ hw
  by_cases h : D₁.val v i = 0
  · by_cases k : D₁.val w i = 0
    · exact h.trans k.symm
    obtain ⟨x,hx,e⟩ := b.available i
    exact (((a.atKey i _ hx).mp ((same _ hx).mpr ((b.atKey i _ hx).mpr ⟨k,e⟩))).1 h).elim
  obtain ⟨x,hx,e⟩ := a.available i
  exact e.symm.trans ((b.atKey i _ hx).mp ((same _ hx).mp ((a.atKey i _ hx).mpr ⟨h,e⟩))).2

theorem rationalIndex (ops : Operations L) (a : S.{u}) (h : a ∈ X)
    (q : ℚ) (v : L.val a = q) : pairSet (rat N q) a ∈ ops.rational := by
  obtain ⟨_,hb,u⟩ := (ops.fn.2 _ (ratIn N q)).1
  exact (PSet.Mem.congr_left (pairSet_congr (.refl _) ((L.eq h hb).mpr
    (v.trans (ops.atRat _ _ u).symm)))).mpr u

theorem indexUnique (ops : Operations L) (hi : i ∈ O) (hj : j ∈ O)
    (u : pairSet i a ∈ ops.rational) (v : pairSet j a ∈ ops.rational) : i.Equiv j := by
  obtain ⟨r,hr⟩ := enumRat N hi
  obtain ⟨s,hs⟩ := enumRat N hj
  have e := ops.atRat r a ((shift hr).mp u)
  have t := ops.atRat s a ((shift hs).mp v)
  have eq : r = s := Rat.cast_injective (e.symm.trans t)
  subst s
  exact hr.trans hs.symm

end IU1795.Ordinary.Density
end

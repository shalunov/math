import EnergySupremum1795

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

variable {p : S.{u}}

def LowerTest (R₁ : Rules c W N) (ops : Operations L) (a p v i : S.{u}) :=
  ∃ x ∈ X, pairSet i x ∈ ops.rational ∧
    (pairSet x ops.zero ∈ ops.order ∨ ∃ y ∈ X, pairSet (pairSet x a) y ∈ ops.powers ∧
      ∃ z ∈ X, Price R₁ ops v p z ∧ pairSet y z ∈ ops.order)

theorem lowerTestD (R₁ : Rules c W N) (ops : Operations L) (ha : a ∈ X) (hp : p ∈ X) :
    Relation c (LowerTest R₁ ops a p) :=
  fun v i => (con c L.inside).some (((con c ops.rationalIn).edge i.wk (var c)).and
    (((con c ops.lt.1).edge (var c) (con c (c.down L.inside ops.zeroIn))).or
      ((con c L.inside).some
        (((con c ops.pow.1).edge ((var c).wk.pair (con c (c.down L.inside ha))) (var c)).and
          ((con c L.inside).some
            ((priceD R₁ ops v.wk.wk.wk (con c (c.down L.inside hp)) (var c)).and
              ((con c ops.lt.1).edge (var c).wk (var c))))))))

variable (D₁ : Coordinates R₁ ops U)

theorem lowerTest (ha : a ∈ X) (hp : p ∈ X) (hq : 2 < L.val a) (eq : L.val p = L.val a/2)
    (hv : v ∈ U) (r : ℚ) :
    LowerTest R₁ ops a p v (rat N r) ↔
      (r:ℝ) < Linear.length R₁ (L.val a) (D₁.val v) := by
  have pos : 0 ≤ Linear.length R₁ (L.val a) (D₁.val v) :=
    IU179.Packing.length_nonneg _ _ _ _ hq _
  constructor
  · rintro ⟨x,hx,u,w⟩
    have val := ops.atRat _ _ u
    by_cases h : (r:ℝ) < 0
    · exact h.trans_le pos
    have nonneg := le_of_not_gt h
    rcases w with g|⟨y,_,e,t,ht,b,s⟩
    · have lt := ((ops.lt.2 _ _).mp g).2.2
      rw [val,ops.atZero] at lt
      exact (h lt).elim
    apply (normBelow D₁ hv hp hq eq _ nonneg).mpr
    have f := exponent L ops _ _ _ e (val.symm ▸ nonneg) (by linarith)
    rw [val] at f
    exact ⟨_,ht,b,f ▸ ((ops.lt.2 _ _).mp s).2.2⟩
  intro lt
  obtain ⟨x,hx,u⟩ := (ops.fn.2 _ (ratIn N r)).1
  have val := ops.atRat _ _ u
  refine ⟨_,hx,u,?_⟩
  rcases lt_or_ge (r:ℝ) 0 with h|h
  · exact .inl ((ops.lt.2 _ _).mpr ⟨hx,ops.zeroIn,by rwa [val,ops.atZero]⟩)
  obtain ⟨t,ht,b,s⟩ := (normBelow D₁ hv hp hq eq _ h).mp lt
  obtain ⟨y,hy,e⟩ := (ops.pow.2.1.2 _ ((prodPair ops.pairs).mpr ⟨hx,ha⟩)).1
  have f := exponent L ops _ _ _ e (val.symm ▸ h) (by linarith)
  exact .inr ⟨_,hy,e,_,ht,b,(ops.lt.2 _ _).mpr ⟨hy,ht,by rwa [f,val]⟩⟩

end IU1795.Ordinary.Total
end

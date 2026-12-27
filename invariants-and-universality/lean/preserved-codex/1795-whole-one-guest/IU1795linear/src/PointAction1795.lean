import RealValue1795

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

def Act (W X e g : S.{u}) (scalar : Bool) (v w d : S.{u}) :=
  ∀ i ∈ W, ∃ a ∈ X, Input X e scalar v i a ∧ ∃ b ∈ X, At X e w i b ∧
    ∃ z ∈ X, At X e d i z ∧ pairSet (pairSet a b) z ∈ g

theorem actD (hw : W ∈ V) (hx : X ∈ V) (he : e ∈ V) (hg : g ∈ V) (scalar : Bool)
    (u : T c R x) (v : T c R y) (w : T c R z) :
    D c R (fun r => Act W X e g scalar (x r) (y r) (z r)) :=
  (con c hw).all ((con c hx).some
    ((inputD hx he scalar u.wk.wk (var c).wk (var c)).and ((con c hx).some
      ((atD hx he v.wk.wk.wk (var c).wk.wk (var c)).and
        ((con c hx).some ((atD hx he w.wk.wk.wk.wk (var c).wk.wk.wk (var c)).and
          ((con c hg).edge ((var c).wk.wk.pair (var c).wk) (var c))))))))

variable {F : ℝ → ℝ → ℝ}

theorem calcAt (op : Op L ops.P g F) (scalar : Bool) (hv : v ∈ (if scalar then X else U))
    (hw : w ∈ U) (i : Site W) :
    ∃ a ∈ X, L.val a = inVal D₁ scalar v i ∧ ∃ b ∈ X, L.val b = D₁.val w i ∧
      ∃ z ∈ X, pairSet (pairSet a b) z ∈ g := by
  obtain ⟨a,ha,u⟩ := inputTotal D₁ scalar hv i
  obtain ⟨b,hb,y⟩ := (D₁.read _ hw).available i
  exact ⟨_,ha,u,_,hb,y,(op.2.1.2 _ ((prodPair ops.pairs).mpr ⟨ha,hb⟩)).1⟩

theorem actIff (op : Op L ops.P g F) (scalar : Bool) (hv : v ∈ (if scalar then X else U))
    (hw : w ∈ U) (hd : d ∈ U) :
    Act W X ops.zero g scalar v w d ↔
      ∀ i, D₁.val d i = F (inVal D₁ scalar v i) (D₁.val w i) := by
  constructor
  · intro h i
    obtain ⟨a,ha,u,b,hb,t,z,hz,r,s⟩ := h _ (repMem i)
    have a₀ := (inputIff D₁ scalar hv (repMem i) ha).mp u
    have b₀ := (coeff D₁ hw (repMem i) hb).mp t
    have z₀ := (coeff D₁ hd (repMem i) hz).mp r
    rw [ptRep] at a₀ b₀ z₀
    rw [← a₀,← b₀,← z₀,op.2.2 _ _ _ s]
  intro h i hi
  obtain ⟨a,ha,u,b,hb,t,z,hz,r⟩ := calcAt D₁ op scalar hv hw (pt hi)
  exact ⟨_,ha,(inputIff D₁ scalar hv hi ha).mpr u,_,hb,(coeff D₁ hw hi hb).mpr t,
    _,hz,(coeff D₁ hd hi hz).mpr (by rw [h,op.2.2 _ _ _ r,u,t]),r⟩

end IU1795.Ordinary.Linear
end

import IU1772ReachBarrier
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Reach
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}

variable {Q : InternalForcing M} {G : Set P.Conditions} {m k' : Nat}


inductive Built (M : ZFSet.{u}) : ZFSet.{u} → Prop where
  | ordinal {x : ZFSet.{u}} : OrdinalSet x → Built M x
  | down {x y : ZFSet.{u}} : Built M x → y ∈ x → Built M y
  | sub {x y : ZFSet.{u}} : Built M x → y ⊆ x → Built M y
  | power {x y : ZFSet.{u}} : Built M x → (∀ z ∈ y, z ⊆ x) → Built M y
  | double {x y : ZFSet.{u}} : Built M x → Built M y → Built M ({x,y} : ZFSet.{u})
  | product {x y : ZFSet.{u}} : Built M x → Built M y → Built M (prod x y)
  | union {x : ZFSet.{u}} : Built M x → Built M (sUnion x)
  | check {x : ZFSet.{u}} {Q : InternalForcing M} : Built M x → Built M Q.carrier → Built M (checkName Q x)
  | generic {Q : InternalForcing M} : Built M Q.carrier → Built M (genericName Q)
  | values {F Y : ZFSet.{u}} : Built M F → (∀ y ∈ Y, ∃ x, pair x y ∈ F) → Built M Y
  | domain {F X : ZFSet.{u}} : Built M F → (∀ x ∈ X, ∃ y, pair x y ∈ F) → Built M X
  | flipped {F Y : ZFSet.{u}} : Built M F → (∀ y ∈ Y, ∃ x, CheckFormula.Flip M F x y) → Built M Y
  | graphs {C X Y : ZFSet.{u}} : C ∈ M → X ∈ M → Built M C → Built M X →
      (∀ F ∈ Y, ∃ x ∈ X, CheckFormula.LeastGraph M C x F) → Built M Y

theorem Limited.generic (h : Limited P G Q.carrier) : Limited P G (genericName Q) := by
  obtain ⟨m,k⟩ := h
  refine ⟨m+1,grow ?_⟩
  intro e l
  obtain ⟨p,hp,rfl⟩ := (mem_genericName Q _).mp l
  exact ((k.down hp).check k).ordered (k.down hp)

theorem Built.limited (B : GroundZF M) (h : Built M x) : Limited P G x := by
  induction h with
  | ordinal o => exact start o
  | down _ l ih => exact ih.down l
  | sub _ l ih => exact ih.sub l
  | power _ l ih => exact ih.pow l
  | double _ _ a b => exact a.double b
  | product _ _ a b => exact a.prod b
  | union _ a => exact a.sunion
  | check _ _ a b => exact a.check b
  | generic _ a => exact a.generic
  | values _ l a => exact a.values l
  | domain _ l a => exact a.domain l
  | flipped _ l a => exact a.flipped l
  | graphs cm xm _ _ l a b => exact Limited.graphs B cm a xm b l

theorem finite_tower (o : OrdinalSet L) (h : Tower N L m U) : Built M U := by
  induction m generalizing U with
  | zero =>
    have e : U = L := h
    exact e.symm ▸ Built.ordinal o
  | succ m ih =>
    obtain ⟨V,t,p⟩ := h
    exact (ih t).power (fun _ l => ((p.2 _).mp l).2)

theorem no_generation (B : GroundZF M) (r : Required P G t) (h : Built M x) :
    ¬Closed (extension P G) t (val P G x) := fun k => r.1 x k (h.limited B)

theorem no_reservoir (B : GroundZF M) (r : Required P G t)
    (cm : χ ∈ M) (tc : t ∈ χ) (a : Stable (extension P G) χ)
    (q : Pow (extension P G) (prod χ χ) Y) (u : Built M A) :
    ∃ z ∈ valid (extension P G) χ Y, ∀ σ ∈ A,
      ¬Ceiling.Point (extension P G) χ z (val P G σ) :=
  (r.2.2 _ cm tc a).2 _ q A (u.limited B)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Reach
end

import RiseStageTest
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

variable {Γ Γ₀ Γ₁ Ω₀ Ω₁ Φ₀ Φ₁ Δ Ξ : V.obj}

variable {A₁ A₂ F₁ F₂ U₁ U₂ E₁ E₂ T₁ T₂ d₁ d₂ w₁ w₂ : V.obj}

variable {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : V.obj}

variable {V₁ V₂ D₂ α₁ α₂ σ₀ σ₁ : V.obj}

open BinaryNames
variable {W' : ZFCModel.{0}} {F' : W'.obj} {e : Inclusion V W'}

theorem old_real (j : Inclusion V W') (h : V.mem x (C V)) : W'.mem (j.j x) (C W') := by
  apply (W'.laws.power_spec _ _).mpr
  intro y m
  obtain ⟨z,k,rfl⟩ := (j.members _ _).mp m
  exact (digit j _).mpr ⟨_,((V.laws.power_spec _ _).mp h) _ k,rfl⟩

theorem stage_image (o : OrderOn V P L)
    (M : Presentation (internalOrder o)) (g : Generic (internalOrder o) G)
    (r : CutsAt V P R) (t : V.Product V.omega P Y)
    (a₀ : V.mem a V.omegaTwo) (c : Cut V P a Q)
    (N : Presentation (internalOrder (cut_order o c)))
    (h : Generic (internalOrder (cut_order o c)) (segment V G Q))
    (j : Inclusion (extension N h) (extension M g))
    (k : ∀ z, j.j ((checkInclusion N h).j z) = (checkInclusion M g).j z) (x : (extension M g).obj) :
    let E := extension M g
    let v := checkInclusion M g
    Appeared E (v.j (V.power Y)) (v.j R) (filterObj M g) E.omega (v.j a) x ↔
      E.mem x (j.j (C (extension N h))) := by
  intro E v
  let K := extension N h
  let u := checkInclusion N h
  have w : Visible v (filterObj M g) G := filter_mem M g
  rw [at_stage r a₀ c w (fun p m => g.valid p m) x,j.members]
  constructor
  · rintro ⟨x₀,U,_,d⟩
    obtain ⟨y,i,z⟩ := small_real N h U
    exact ⟨_,i,digit_equality u v j k i x₀ (fun n m => (z _ m).trans (d _ m).symm)⟩
  rintro ⟨y,i,rfl⟩
  obtain ⟨τ,rfl⟩ := as_name h y
  obtain ⟨U,d⟩ := Cross.digits N V.omega τ
  refine ⟨old_real j i,U,(V.laws.power_spec _ _).mpr ?_,?_⟩
  · intro z m
    obtain ⟨_,_,b,f,rfl⟩ := d.1 _ m
    exact (t _).mpr ⟨_,_,b,((c _).mp ((N.valid _).mp f)).1,rfl⟩
  intro n m
  have a := j.mem (u.j n) (h.name τ)
  rw [show v.j n = j.j (u.j n) from (k n).symm]
  exact a.trans (digit_mem N d h m)

end IU13B2.Dyadic.InternalTree.Rise

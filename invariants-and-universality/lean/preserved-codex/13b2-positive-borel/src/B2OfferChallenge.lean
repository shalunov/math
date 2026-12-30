import B2DenseOffers
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
variable {gs : Set V.obj} {z : Generic (levyOrder V δ) gs}

/-- Lift a local ground supply for each one-letter extension. No chosen
    index, generic density or existence of a play is required below. -/
theorem finiteChallenge.of_ground
    {F : (extension (levyPresentation V δ) z).obj}
    (offers : groundOffers V z ρ F) :
    let e := checkInclusion (levyPresentation V δ) z
    let E := extension (levyPresentation V δ) z
    ∀ γ T R P I K H L d, (∃ A, E.Map T E.omega A) → levelTree E γ T →
      (∀ w, wordAt E γ T E.empty w →
        ∃ α, E.mem α H ∧ E.atPair K (E.ordered w (E.app F (E.app I E.empty))) α) →
      (∀ i w n α, wordAt E γ T i w → E.mem n E.omega → E.mem α H →
        E.atPair K (E.ordered w (E.app F (E.app I n))) α →
        ∃ β, E.mem β α ∧ E.mem β H ∧ E.atPair L (E.ordered w n) β) →
      (∀ i w u n β, wordAt E γ T i w → wordAt E γ T (E.succ i) u → E.sub w u →
        E.mem n E.omega → E.mem β H → E.atPair L (E.ordered w n) β →
        ∃ d₀ A, V.Map d₀ δ δ ∧ highOffers V δ d₀ A ∧
          (∀ j, V.mem j δ → E.app d (e.j (V.app ρ j)) = e.j (V.app d₀ j)) ∧
          ∀ j, V.mem j δ → V.mem j A →
            E.atPair K (E.ordered u (e.j (V.app ρ j))) β ∧
            ∀ k, E.mem k E.omega → (n = k ∨ E.mem n k) →
              E.mem (E.app d (E.app F (E.app I k))) (E.app d (e.j (V.app ρ j))) →
              E.atPair R (E.app P (E.succ k)) (e.j (V.app ρ j))) →
      finiteChallenge E γ T R F P I d K H L := by
  intro e E γ T R P I K H L d m t c s a
  refine ⟨m,t,c,s,?_⟩
  intro i w u n β p q r v k l b y
  obtain ⟨d₀,A,g,h,f,x⟩ := a i w u n β p q r v k l
  obtain ⟨j,z₀,jw,bj,zd,za,o,earlier⟩ := offers d₀ A g h d f b y
  refine ⟨j,jw,bj,earlier,?_⟩
  rw [o]
  exact x z₀ zd za


end IU13B2.Dyadic.InternalTree.Loom

import TreeUniformForcing
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
namespace SyntaxAll

def Presented (V : ZFCModel.{0}) (P E : V.obj) :=
  (∀ x, V.mem x P → V.atPair E x x) ∧
  (∀ x y, V.atPair E x y → V.mem x P ∧ V.mem y P) ∧
  ∀ x y z, V.atPair E x y → V.atPair E y z → V.atPair E x z

def test (V : ZFCModel.{0}) (E R p x y : V.obj) :=
  Interpret V E (Arg V R x y) Cross.entryF p

def Coherent (V : ZFCModel.{0}) (ψ : Formula) (w b : V.obj) :=
  ∀ P E, Presented V P E → ∀ o z R,
    Checked V P w o → Checked V P b z → Mixed V ψ P E o z R →
    ∀ p x y t, V.mem p P → test V E R p x y → test V E R p y t → test V E R p x t

theorem coherenceF (ψ : Formula) :
    Uniform (fun M s => Coherent M ψ (s 0) (s 1)) := by
  unfold Coherent Presented test
  repeat first | apply mixF | apply checkedF | apply argF | apply entryF | apply memF
               | apply con | apply allF | apply toF

theorem presented {O : IU11121.Forcing.Order V.toSets} (B : Presentation O) :
    Presented V B.carrier B.edges := by
  refine ⟨fun _ h => (B.edge _ _).mpr (self ((B.valid _).mp h)),?_,?_⟩
  · intro x y l
    have r := (B.edge x y).mp l
    exact ⟨(B.valid _).mpr r.1,(B.valid _).mpr r.2.1⟩
  intro x y z i j
  exact (B.edge _ _).mpr (((B.edge _ _).mp i).trans ((B.edge _ _).mp j))

theorem realize (h : Presented V P E) :
    ∃ O : IU11121.Forcing.Order V.toSets, ∃ B : Presentation O,
      B.carrier = P ∧ B.edges = E := by
  have ord : OrderOn V P E := ⟨h.1,fun x y z _ _ _ => h.2.2 x y z⟩
  refine ⟨Cross.internalOrder ord,⟨P,E,fun _ => Iff.rfl,?_⟩,rfl,rfl⟩
  intro x y
  exact ⟨fun i => ⟨(h.2.1 _ _ i).1,(h.2.1 _ _ i).2,i⟩,fun r => r.2.2⟩

/-- Only the closed statement with the distinguished parameters ω, ∅ is
transferred. The auxiliary hull has a genuine countability proof. -/
theorem lift_coherence (V : ZFCModel.{0}) (ψ : Formula)
    (t : ∀ M : ZFCModel.{0}, Countable M.obj → Coherent M ψ M.omega M.empty) :
    Coherent V ψ V.omega V.empty := by
  let H : ZFCModel.{0} := ⟨IU11121.Hull.small V.toSets,IU11121.Hull.laws V.toSets V.laws⟩
  have c : Countable H.obj := Set.countable_range (fun i => IU11121.Hull.run V.toSets i 0)
  obtain ⟨φ,h⟩ := coherenceF ψ
  let s := push H.omega (H.env H.empty)
  exact (h V (fun i => (s i).val)).mp
    ((IU11121.Hull.holds V.toSets φ s).mp ((h H s).mpr (t H c)))
end SyntaxAll

end IU13B2.Dyadic.InternalTree

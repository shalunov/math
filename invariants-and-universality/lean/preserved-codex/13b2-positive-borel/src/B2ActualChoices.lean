import B2ActualCopies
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

def moveAlphabet (V : ZFCModel.{0}) (D F : V.obj) :=
  V.Map F V.omega D ∧
  ∀ X R, (∀ x, V.mem x X → ∃ a, V.mem a D ∧ V.atPair R x a) →
    ∃ I L, V.Map I X V.omega ∧ V.Map L X D ∧
      ∀ x, V.mem x X → LeastLegal V R F x (V.app I x) ∧
        V.app L x = V.app F (V.app I x) ∧ V.atPair R x (V.app L x)

def challengeData (V : ZFCModel.{0}) (D F γ : V.obj)
    (tree : V.obj → V.obj → V.obj) :=
  ∃ Y R d δ, V.Map d D δ ∧
    (∀ x, V.mem x Y → ∃ a, V.mem a D ∧ V.atPair R x a) ∧
    ∀ I L, V.Map I Y V.omega → V.Map L Y D →
      (∀ y, V.mem y Y → LeastLegal V R F y (V.app I y) ∧
        V.app L y = V.app F (V.app I y) ∧ V.atPair R y (V.app L y)) →
      ∃ X a D₀ D₁ B, playMachine V X a D₀ D₁ ∧
        ∀ x y U, V.mem x (C V) → V.mem y (C V) →
          gamePath V X a D₀ D₁ y U → playRead V false U B x →
          ∃ P, V.Map P V.omega Y ∧
            (∀ n, V.mem n V.omega → V.isTrans (V.app d (V.app L (V.app P n)))) ∧
            (∀ n, V.mem n V.omega → V.mem (V.app d (V.app L (V.app P n)))
              (V.app d (V.app L (V.app P (V.succ n))))) ∧
            ∀ J, V.Map J V.omega V.omega → (∀ i, V.mem i V.omega → V.app J i = V.app I (V.app P i)) →
              ∃ K H W, finiteChallenge V γ (tree x y) R F P J d K H W

theorem challengeData.lead {tree : V.obj → V.obj → V.obj}
    (h : challengeData V D F γ tree) (m : moveAlphabet V D F) :
    leadWinsOn V (fun x y => ¬treePass V γ (tree x y)) := by
  obtain ⟨Y,R,d,δ,t,q,w⟩ := h
  obtain ⟨I,L,i,l,e⟩ := m.2 Y R q
  obtain ⟨X,a,D₀,D₁,B,s,b⟩ := w I L i l e
  obtain ⟨f,c,k⟩ := s.strategy false B
  refine ⟨f,c,?_⟩
  intro y u
  obtain ⟨U,g,r⟩ := k _ u
  obtain ⟨P,p,v,z,j⟩ := b _ _ U (c.1.2 _ u).1 u g r
  obtain ⟨J,o,hj⟩ := sequence_of_choices p i
  obtain ⟨_,_,_,h⟩ := j _ o hj
  have eq : ∀ n, V.mem n V.omega → V.app F (V.app J n) = V.app L (V.app P n) := by
    intro n a
    rw [hj _ a,(e _ (p.2 _ a).1).2.1]
  apply h.avoid _ m.1
  refine choiceRun.from_steps o m.1 t ?_ ?_ ?_
  · intro n a
    rw [hj _ a]
    exact (e _ (p.2 _ a).1).1
  · intro n a
    rw [eq _ a]
    exact v _ a
  intro n a
  rw [eq _ a,eq _ (V.laws.infinity.1.2 _ a)]
  exact z _ a


end IU13B2.Dyadic.InternalTree.Loom

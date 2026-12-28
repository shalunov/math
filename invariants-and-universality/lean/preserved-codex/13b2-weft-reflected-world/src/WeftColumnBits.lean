import WeftRenumber
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

theorem omega_representation (w : BorelC V B) :
    ∃ L K i R f, Circuit V V.omega L R f ∧ V.mem i V.omega ∧
      ∀ t, V.mem t (C V) → (V.mem t B ↔ Lit V V.omega L K t i) := by
  obtain ⟨A,L,K,i,_,_,_,c,a,v⟩ := circuit_of_borel w
  obtain ⟨g,L',K',h⟩ := number_circuit c.1 a L K
  obtain ⟨j,b,rfl⟩ := h.2.1 _ a
  obtain ⟨_,q⟩ := numbered_rank c h
  refine ⟨L',K',j,_,_,q,b,?_⟩
  intro t r
  obtain ⟨_,s,_⟩ := solved c K t
  obtain ⟨_,u,e⟩ := numbered_values h s r
  exact (v _ r).trans ((settled_iff c s a).symm.trans ((e _ b).symm.trans (settled_iff q u b)))

def codePair (V : ZFCModel.{0}) (π L n : V.obj) :=
  ∃ i j, V.atPair L i j ∧ Address V π i j n

def bitTable (V : ZFCModel.{0}) (π L K i a b c k n : V.obj) :=
  (k = a ∧ codePair V π L n) ∨ (k = b ∧ codePair V π K n) ∨ (k = c ∧ n = i)

theorem table_bits (d : Grid V π) (L K i : V.obj) :
    ∃ z, V.mem z (C V) ∧ ∀ k n, V.mem k V.omega → V.mem n V.omega →
      (Bit V π z k n ↔ bitTable V π L K i V.empty V.one V.two k n) := by
  obtain ⟨z,q⟩ := V.cut V.omega (push π (push L (push K (push i (push V.empty (push V.one (V.env V.two)))))))
    (fun s => ∃ k n, Address V (s 1) k n (s 0) ∧
      bitTable V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) k n)
    (by unfold bitTable codePair Address; int16410)
  refine ⟨z,(V.laws.power_spec _ _).mpr (fun _ p => ((q _).mp p).1),?_⟩
  intro k n b c
  constructor
  · rintro ⟨j,m,h⟩
    obtain ⟨_,_,_,p,y⟩ := (q _).mp m
    obtain ⟨rfl,rfl⟩ := d.unique h p
    exact y
  intro y
  obtain ⟨_,u,v⟩ := d.total b c
  exact ⟨_,(q _).mpr ⟨u,_,_,v,y⟩,v⟩

end IU13B2.Dyadic.InternalTree.Loom

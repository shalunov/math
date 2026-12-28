import RelayHeightVerdicts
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

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem relationWF.no_stream (a : relationWF V V.omega π t)
    (m : V.Map b V.omega V.omega) (s : ∀ n, V.mem n V.omega →
      Bit V π t (V.app b n) (V.app b (V.succ n))) : False := by
  obtain ⟨S,u⟩ := V.cut V.omega (push V.omega (V.env b))
    (fun z => ∃ n, V.mem n (z 1) ∧ V.atPair (z 2) n (z 0)) (by int16410)
  have hit (n) (i : V.mem n V.omega) : V.mem (V.app b n) S :=
    (u _).mpr ⟨(m.2 _ i).1,n,i,(m.2 _ i).2⟩
  obtain ⟨j,h,v⟩ := a S (fun _ p => ((u _).mp p).1) ⟨_,hit _ V.laws.infinity.1.1⟩
  obtain ⟨_,n,i,w⟩ := (u _).mp h
  change V.atPair b n j at w
  rw [←map_at m w] at v
  exact v _ (hit _ (V.laws.infinity.1.2 _ i)) (s _ i)

theorem nestedRows.edge (h : nestedRows V A g) (d : Grid V π)
    (u : V.mem i V.omega) (v : V.mem j V.omega)
    (e : ∀ n, V.mem n V.omega → (V.mem n t ↔ onTail V g (fun x => V.mem n x)))
    (p : onTail V g (fun x => Bit V π x i j)) : Bit V π t i j := by
  obtain ⟨k,q,w⟩ := d.total u v
  obtain ⟨n,m,l⟩ := p
  obtain ⟨_,_⟩ := h.inhabited _ m
  refine ⟨k,(e _ q).mpr ⟨n,m,?_⟩,w⟩
  intro x a
  obtain ⟨z,b,r⟩ := l x a
  have eq : k = z := (map_at d.choose_spec.2.1 (address_iff.mp w)).symm.trans
    (map_at d.choose_spec.2.1 (address_iff.mp r))
  rwa [eq]

theorem borel_height_bound (d : Grid V π) (a : BorelC V A)
    (z : ∀ x, V.mem x A → relationWF V V.omega π x) (m : V.mem i V.omega) :
    ¬ highAt V V.omega V.omegaOne π A i := by
  intro h
  obtain ⟨_,L,K,k,_,s,w⟩ := code_borel d a
  obtain ⟨e,_,_,c⟩ := saved_iff.mp s
  obtain ⟨b,g,p,q,_,_,u⟩ := h.chain c a.1 m K
  have rows : nestedRows V A g := by
    refine ⟨q,?_,fun n v => (u n v).2.1⟩
    intro n v
    obtain ⟨_,x,_,_,j,_⟩ := (u n v).1 _
      (V.laws.omegaOne_spec.1.1.1 _ V.laws.omegaOne_spec.2.1 _ V.laws.infinity.1.1)
    exact ⟨x,j⟩
  obtain ⟨t,j,r⟩ := rows.limit
  have b₁ := rows.read c (fun n v => (u n v).2.2.2.2) j r e.2.2.1
    (fun _ y => (w _ (a.1 _ y)).mp y)
  apply (z _ ((w _ j).mpr b₁)).no_stream p
  intro n v
  have l := V.laws.infinity.1.2 _ v
  exact rows.edge d (p.2 _ v).1 (p.2 _ l).1 r ⟨_,l,(u n v).2.2.1⟩

end IU13B2.Dyadic.InternalTree.Loom

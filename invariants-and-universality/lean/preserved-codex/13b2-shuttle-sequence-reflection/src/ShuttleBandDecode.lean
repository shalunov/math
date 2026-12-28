import ShuttleBandAssign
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

variable {K₀ J₀ : V.obj} {t' Y' : E.obj}
variable (b' : NetworkPins V U A f i Z X R K₀ J₀)

theorem NetworkPins.decode (a : NetworkPins V U A f i Z X R K₀ J₀) (m : V.Map f D Y)
    (v : Solved V X R K₀ J₀ F) :
    ∃ t, V.mem t (C V) ∧ ∀ x, V.mem x U → (V.mem x Z ↔ testPoint V (V.app f x) t) := by
  obtain ⟨t,b⟩ := V.cut V.omega (push V.empty (V.env F)) (fun s =>
    V.atPair (s 2) (s 1) (s 0)) (by int16410)
  change ∀ n, V.mem n t ↔ V.mem n V.omega ∧ V.mem (port V n) F at b
  obtain ⟨d,q⟩ := (assignments a (diagonal V) F v.1.1).mp v
  change ∀ p, V.mem p X → (V.mem p F ↔ ¬∃ z, V.mem z X ∧ V.atPair R p z ∧ V.mem z F) at q
  refine ⟨t,(V.laws.power_spec _ _).mpr (fun _ h => ((b _).mp h).1),?_⟩
  intro x u
  obtain ⟨L,K,R',g,o,r⟩ := a.band.row _ u
  obtain ⟨B,y⟩ := V.cut A (push x (push V.one (V.env F)))
    (fun s => ∃ p, p = V.ordered (s 1) (s 0) ∧ V.atPair (s 3) (s 2) p) (by int16410)
  have c (j) (l : V.mem j A) : V.mem j B ↔ V.mem (mask V x j) F := by
    refine (y j).trans ⟨?_,fun w => ⟨l,_,rfl,w⟩⟩
    rintro ⟨_,_,rfl,w⟩
    exact w
  have w : Settled V A L K t A B := by
    refine ⟨⟨refl _,fun _ _ _ i _ => i⟩,?_⟩
    intro j l
    rw [c _ l,q _ (a.all.cell u l),a.cell_test u l r (fun p => V.mem p F)]
    apply and_congr <;> apply not_congr
    · exact exists_congr fun n => by rw [b]; tauto
    exact exists_congr fun k => and_congr_right fun h => and_congr_right fun _ => (c _ h).symm
  obtain ⟨H,z,k⟩ := solved o K t
  rw [map_at m ((r _).mpr rfl),describe_point]
  exact (d x u).trans ((c _ a.band.root).symm.trans ((together o w z a.band.root a.band.root).trans
    ((k _).trans (and_iff_right a.band.root))))

end IU13B2.Dyadic.InternalTree.Loom

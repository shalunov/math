import B2HeightSequence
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
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

open RankSets
variable {π₀ Q₀ Y₀' T₀ : N₀.obj}

variable {V₀ E₁ E₂ o c' : V.obj}

theorem risingPlay.hits (s : risingPlay V R F P I d δ) (m : V.Map F V.omega D)
    (h : V.mem n V.omega) (U : V.obj → Prop)
    (offers : ∀ b, V.mem b V.omega → ∃ j, V.mem j V.omega ∧ V.mem b j ∧
      U (V.app F j) ∧ ∀ i, V.mem i j → V.mem (V.app d (V.app F i)) (V.app d (V.app F j)))
    (elig : ∀ i x, V.mem i δ → V.mem x D → U x → V.mem i (V.app d x) → V.atPair R i x) :
    ∃ k, V.mem k V.omega ∧ V.mem n k ∧ U (V.app F (V.app I k)) := by
  obtain ⟨b,w,z⟩ := choice_prefix_bound s.choices.indices h
  obtain ⟨j,g,v,c,l⟩ := offers _ w
  have earlier (i) (r : i = n ∨ V.mem i n) :=
    V.omega_ord.2.1 _ g _ v _ (z i r)
  have leg (i) (u : V.mem i V.omega) (_ : n = i ∨ V.mem n i)
      (bound : V.mem (V.app d (V.app F (V.app I i))) (V.app d (V.app F j))) :
      V.atPair R (V.app P (V.succ i)) (V.app F j) := by
    apply elig _ _ (s.states.2 _ (V.laws.infinity.1.2 _ u)).1 (m.2 _ g).1 c
    rwa [s.step _ u]
  obtain ⟨k,a,b',e⟩ := s.choices.hits h g earlier l leg m
  exact ⟨k,a,b',by rwa [e]⟩

theorem risingPlay.dominates (s : risingPlay V R F P I d δ) (m : V.Map F V.omega D)
    (h : V.mem n V.omega) (v : V.mem z V.omega)
    (U : V.obj → Prop)
    (offers : ∀ b, V.mem b V.omega → ∃ j, V.mem j V.omega ∧ V.mem b j ∧
      U (V.app F j) ∧ ∀ i, V.mem i j → V.mem (V.app d (V.app F i)) (V.app d (V.app F j)))
    (elig : ∀ i x, V.mem i δ → V.mem x D → U x → V.mem i (V.app d x) → V.atPair R i x) :
    ∃ k, V.mem k V.omega ∧ V.mem n k ∧ U (V.app F (V.app I k)) ∧
      V.mem (V.app d (V.app F z)) (V.app P (V.succ k)) := by
  let W x := U x ∧ V.mem (V.app d (V.app F z)) (V.app d x)
  have o (b) (p : V.mem b V.omega) : ∃ j, V.mem j V.omega ∧ V.mem b j ∧
      W (V.app F j) ∧ ∀ i, V.mem i j → V.mem (V.app d (V.app F i)) (V.app d (V.app F j)) := by
    obtain ⟨t,w,l,r⟩ := InternalTree.larger (V.laws.infinity.1.2 _ p) (V.laws.infinity.1.2 _ v)
    obtain ⟨j,u,g,c,e⟩ := offers t w
    have tr := V.omega_ord.2.1 j u
    exact ⟨j,u,tr _ g _ (l _ (at_top _ _)),⟨c,e _ (tr _ g _ (r _ (at_top _ _)))⟩,e⟩
  obtain ⟨k,a,b',c,t⟩ := s.hits m h W o (fun i x r w b => elig i x r w b.1)
  exact ⟨k,a,b',c,by rwa [s.step _ a]⟩


end IU13B2.Dyadic.InternalTree.Loom

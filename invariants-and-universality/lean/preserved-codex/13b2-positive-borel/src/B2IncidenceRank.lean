import B2StableOffers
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

variable {a' : actualAlphabet V δ} {G' D' T' U' γ' : N₀.obj}

theorem rankIncidence.challenge (m : V.Map f A θ)
    (r : rankIncidence V A θ f D K L) (l : levelTree V γ T) (s : ∃ Y, V.Map T V.omega Y)
    (u : ∀ w, wordAt V γ T V.empty w → V.mem w A)
    (q : ∀ i w v, wordAt V γ T i w → wordAt V γ T (V.succ i) v → V.sub w v →
      V.mem v A ∧ V.mem (V.app f v) (V.app f w))
    (h : stableOffers V R F P I d) (j : V.Map I V.omega V.omega) (b : V.Map F V.omega D) :
    finiteChallenge V γ T R F P I d K (V.succ θ) L := by
  have chosen (n) (z : V.mem n V.omega) := (b.2 _ (j.2 _ z).1).1
  refine ⟨s,l,?_,?_,?_⟩
  · intro w t
    have e := at_top V θ
    exact ⟨θ,e,(r.weak _ _ _ (chosen _ V.laws.infinity.1.1) e).mpr
      ⟨u _ t,(m.2 _ (u _ t)).1⟩⟩
  · intro i w n α _ nw a k
    obtain ⟨wa,lt⟩ := (r.weak _ _ _ (chosen _ nw) a).mp k
    have g := (V.mem_succ θ _).mpr (.inl (m.2 _ wa).1)
    exact ⟨_,lt,g,(r.exactRank _ _ _ nw g).mpr ⟨wa,rfl⟩⟩
  intro i w v n β w₁ v₁ sub nw a k x xw
  obtain ⟨_,rfl⟩ := (r.exactRank _ _ _ nw a).mp k
  obtain ⟨e,p,g,z,y⟩ := h x xw
  exact ⟨e,p,g,z,(r.weak _ _ _ (b.2 _ p).1 a).mpr (q _ _ _ w₁ v₁ sub),fun j' i' _ => y j' i'⟩

theorem rootWord.empty (r : wordAt V γ T V.empty w) : w = V.empty := by
  apply V.laws.ext
  intro z
  refine ⟨fun a => ?_, fun b => (V.laws.empty_spec _ b).elim⟩
  obtain ⟨x,v,_⟩ := r.2.2.1 z a
  exact (V.laws.empty_spec _ v).elim

end IU13B2.Dyadic.InternalTree.Loom

import B2ActualRun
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

structure rankIncidence (V : ZFCModel.{0}) (A θ f D K L : V.obj) : Prop where
  weak : ∀ w e α, V.mem e D → V.mem α (V.succ θ) →
    (V.atPair K (V.ordered w e) α ↔ V.mem w A ∧ V.mem (V.app f w) α)
  exactRank : ∀ w n α, V.mem n V.omega → V.mem α (V.succ θ) →
    (V.atPair L (V.ordered w n) α ↔ V.mem w A ∧ V.app f w = α)

theorem rankIncidence.make (m : V.Map f A θ) (D : V.obj) :
    ∃ K L, rankIncidence V A θ f D K L := by
  obtain ⟨X,p⟩ := V.cartesian A D
  obtain ⟨Y,q⟩ := V.cartesian A V.omega
  obtain ⟨K,r⟩ := V.relate X (V.succ θ) (V.env f)
    (fun s => ∃ w e b, s 0 = V.ordered w e ∧ V.atPair (s 2) w b ∧ V.mem b (s 1))
    (by sets16410)
  obtain ⟨L,u⟩ := V.relate Y (V.succ θ) (V.env f)
    (fun s => ∃ w e, s 0 = V.ordered w e ∧ V.atPair (s 2) w (s 1))
    (by sets16410)
  refine ⟨K,L,?_,?_⟩
  · intro w e α d h
    constructor
    · intro k
      obtain ⟨x,y,a,_,z⟩ := r.1 _ k
      have j := (ordered_inj (M := V) z).1
      subst x
      obtain ⟨w',e',b,eq,t,v⟩ := (r.2 _ _ a h).mp k
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact ⟨(pair_domain m t).1,(map_at m t).symm ▸ v⟩
    rintro ⟨a,b⟩
    exact (r.2 _ _ ((product_entry p _ _).mpr ⟨a,d⟩) h).mpr ⟨_,_,_,rfl,(m.2 _ a).2,b⟩
  intro w n α d h
  constructor
  · intro k
    obtain ⟨x,y,a,_,z⟩ := u.1 _ k
    have j := (ordered_inj (M := V) z).1
    subst x
    obtain ⟨w',n',eq,t⟩ := (u.2 _ _ a h).mp k
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    exact ⟨(pair_domain m t).1,map_at m t⟩
  rintro ⟨a,rfl⟩
  exact (u.2 _ _ ((product_entry q _ _).mpr ⟨a,d⟩) h).mpr ⟨_,_,rfl,(m.2 _ a).2⟩

end IU13B2.Dyadic.InternalTree.Loom

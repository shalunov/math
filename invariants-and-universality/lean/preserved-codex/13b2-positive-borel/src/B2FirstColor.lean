import B2GroundTables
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

open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}

/-- The competition is between two columns in the same ordinal interval.
    Equal first hits count against the reply. -/
def firstColor (V : ZFCModel.{0}) (Λ K L f m r α : V.obj) :=
  V.mem α Λ ∧ (V.atPair K (V.ordered f m) α ∨ V.atPair L (V.ordered f r) α) ∧
  ∀ y, V.mem y α → ¬ (V.atPair K (V.ordered f m) y ∨ V.atPair L (V.ordered f r) y)

theorem firstColor.pick (o : V.Ordinal Λ) (h : V.mem α Λ) (m₀ : V.atPair K (V.ordered f m) α)
    (L r : V.obj) : ∃ y, firstColor V Λ K L f m r y ∧ (y = α ∨ V.mem y α) := by
  obtain ⟨A,hA⟩ := V.cut (V.succ α) (push K (push L (push (V.ordered f m) (V.env (V.ordered f r)))))
    (fun s => V.atPair (s 1) (s 3) (s 0) ∨ V.atPair (s 2) (s 4) (s 0)) (by sets16410)
  change ∀ z, V.mem z A ↔ V.mem z (V.succ α) ∧
    (V.atPair K (V.ordered f m) z ∨ V.atPair L (V.ordered f r) z) at hA
  obtain ⟨z,fz,p⟩ := V.laws.foundation A (nonempty_set ((hA α).mpr ⟨at_top _ _,.inl m₀⟩))
  obtain ⟨zα,f₁⟩ := (hA _).mp fz
  have e := (V.mem_succ _ _).mp zα
  have zΛ := e.elim (o.1 _ h _) (fun a => a.symm ▸ h)
  exact ⟨z,⟨zΛ,f₁,fun y t c => p y t ((hA _).mpr
    ⟨(ordinal_succ_native (ord_mem o h)).1 _ zα _ t,c⟩)⟩,e.symm⟩

def firstReply (V : ZFCModel.{0}) (Λ K L S m r : V.obj) :=
  ∀ f, V.mem f S → ∀ α, firstColor V Λ K L f m r α → ¬ V.atPair K (V.ordered f m) α

theorem firstReply.criterion (o : V.Ordinal Λ) :
    firstReply V Λ K L B m r ↔
      ∀ f, V.mem f B → ∀ α, V.mem α Λ → V.atPair K (V.ordered f m) α →
        ∃ β, V.mem β α ∧ V.mem β Λ ∧ V.atPair L (V.ordered f r) β := by
  constructor
  · intro q f a α b c
    obtain ⟨y,w,g⟩ := firstColor.pick o b c L r
    have n := q f a y w
    exact ⟨y,g.resolve_left (fun e => n (e.symm ▸ c)),w.1,w.2.1.resolve_left n⟩
  intro q f a α g h
  obtain ⟨β,u,_,l⟩ := q f a α g.1 h
  exact g.2.2 β u (.inr l)


end IU13B2.Dyadic.InternalTree.Loom

import B2FirstColor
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

/-- At the first upper occurrence, check the *height* of the lower
    column. The indices of the two tapes are offset by two. -/
def roleMatch (V : ZFCModel.{0}) (Λ K L S m r : V.obj) :=
  ∀ f a b α, V.mem f S → a = V.ordered f m → b = V.ordered f r →
    V.mem α Λ → V.atPair K a α → (∀ i, V.mem i α → ¬ V.atPair K a i) →
      ∃ β i j, V.atPair L b β ∧ i = V.succ β ∧ j = V.succ i ∧ V.mem j α

theorem roleMatch.at_upper (h : roleMatch V Λ K L B m r) (o : V.Ordinal Λ)
    (q : V.mem f B) (s : V.mem α Λ) (a : V.atPair K (V.ordered f m) α) :
    ∃ β, V.mem β α ∧ V.mem β Λ ∧ V.mem (plusThree V β) (V.succ α) ∧
      V.atPair L (V.ordered f r) β := by
  obtain ⟨x,l,u⟩ := firstColor.pick o s a K m
  have y := l.2.1.elim id id
  obtain ⟨β,_,_,b,rfl,rfl,t⟩ := h _ _ _ _ q rfl rfl l.1 y (fun i p k => l.2.2 i p (.inl k))
  have c := ord_mem o s
  have w : V.mem (V.succ (V.succ β)) α := u.elim (fun e => e ▸ t) fun g => c.1 _ g _ t
  have z := c.1 _ (c.1 _ w _ (at_top _ _)) _ (at_top _ _)
  refine ⟨β,z,o.1 _ s _ z,?_,b⟩
  apply (ord_compare (ordinal_succ_native (ord_mem c w)) (ordinal_succ_native c)).resolve_left
  intro d
  have t₀ := d _ (at_top _ _)
  exact not_self (((V.mem_succ _ _).mp t₀).elim (fun r => c.1 _ w _ r) (fun e => e ▸ w))

theorem roleMatch.priority (h : roleMatch V Λ K L B m r) (o : V.Ordinal Λ) :
    firstReply V Λ K L B m r := by
  apply (firstReply.criterion o).mpr
  intro f w α x y
  obtain ⟨β,i,j,_,b⟩ := h.at_upper o w x y
  exact ⟨β,i,j,b⟩


end IU13B2.Dyadic.InternalTree.Loom

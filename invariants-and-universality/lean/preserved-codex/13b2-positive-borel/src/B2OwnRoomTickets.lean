import B2OwnRoomGround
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
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


variable {D₀ D₁ S₁ S₂ : V.obj}
variable {M₁ M₂ J₁ J₂ T₁ T₂ k₁ k₂ x₁ y₁ z₁ z₂ X₁ X₂ o₀ o₁ o₂ : V.obj}

theorem relativeTicket.addRecord (V : ZFCModel.{0}) (a b n m : Nat) :
    relativeTicket V (fun _ s => s a = recordAdd V (s b) (s n) (s m)) := by
  have r : relativeTicket V (fun _ s => V.atPair (s a) (s n) (s m) ∧ V.sub (s b) (s a) ∧
      ∀ i, V.mem i (s a) → V.mem i (s b) ∨ i = V.ordered (s n) (s m)) := by
    repeat' first | apply relativeTicket.atPair | apply relativeTicket.sub | apply relativeTicket.both |
      apply relativeTicket.inside | apply relativeTicket.either | apply relativeTicket.mem |
      apply relativeTicket.pair
  apply r.congr
  intro U s
  unfold recordAdd
  constructor
  · rintro ⟨p,q,t⟩
    apply V.laws.ext
    intro i
    rw [V.adjoin_iff]
    exact ⟨t i,by rintro (v|rfl); exact q _ v; exact p⟩
  intro e
  rw [e]
  exact ⟨(V.adjoin_iff _ _ _).mpr (.inr rfl),fun _ v => (V.adjoin_iff _ _ _).mpr (.inl v),
    fun _ => (V.adjoin_iff _ _ _).mp⟩

theorem relativeTicket.bits (V : ZFCModel.{0}) (a n b : Nat) :
    relativeTicket V (fun _ s => takeBits V (s a) (s n) (s b)) := by
  have t : relativeTicket V (fun _ s => V.sub (s b) (s n) ∧ MatchesWord V (s b) (s a) (s n)) := by
    unfold MatchesWord
    repeat' first | apply relativeTicket.sub | apply relativeTicket.both | apply relativeTicket.inside |
      apply relativeTicket.iff | apply relativeTicket.mem
  apply t.congr
  intro U s
  exact ⟨fun ⟨h,r⟩ i => ⟨fun v => ⟨h _ v,(r _ (h _ v)).mp v⟩,
    fun v => (r _ v.1).mpr v.2⟩,fun p => ⟨fun _ v => ((p _).mp v).1,fun _ v => p.within v⟩⟩

theorem relativeTicket.ink (V : ZFCModel.{0}) (n x y : Nat) :
    relativeTicket V (fun _ s => inkStep V (s n) (s x) (s y)) := by
  simp only [inkStep.components,MatchesWord]
  repeat' first | apply relativeTicket.both | apply relativeTicket.inside | apply relativeTicket.either |
    apply relativeTicket.iff | apply relativeTicket.mem | apply relativeTicket.eq

end IU13B2.Dyadic.InternalTree.Loom

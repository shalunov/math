import B2PolicyMovesBank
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


theorem markedLetter.reply
    (z : markedLetter G a₀ d c X τ W A₀ j K f n u v m κ p N U Z)
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (bank : markedBank G a₀ d X τ W A₀ j i L f β P U)
    (x : V.mem ν δ) (o : V.Ordinal θ) (dt : V.mem δ θ) :
    ∃ μ Y F, V.mem ν μ ∧ V.mem κ μ ∧ highRow G a₀ d X f τ W A₀ j i L β μ Y ∧
      returnMark a₀ Q m κ μ Y Z F ∧ acceptedShift a₀ Q m κ μ Y Z θ ∧
      earlierSaved a₀ Q m κ μ Y Z θ := by
  have a := z.record.upperWidth.1
  have oj := h.arena.large.matching.1
  obtain ⟨μ,Y,w,k,row⟩ : ∃ μ Y, V.mem ν μ ∧ V.mem κ μ ∧
      highRow G a₀ d X f τ W A₀ j i L β μ Y := by
    rcases l.1.1.1.2.2 _ _ x a with rfl|e|e
    · obtain ⟨μ,Y,k,r⟩ := bank.2.2 _ a
      exact ⟨μ,Y,k,k,r⟩
    · obtain ⟨μ,Y,k,r⟩ := bank.2.2 _ a
      exact ⟨μ,Y,(ord_mem l.1.1.1 r.large).1 _ k _ e,k,r⟩
    obtain ⟨μ,Y,k,r⟩ := bank.2.2 _ x
    exact ⟨μ,Y,k,(ord_mem l.1.1.1 r.large).1 _ k _ e,r⟩
  have no := h.clears (β:=β) l.1 z.tag z.upper z.record
  obtain ⟨F,t⟩ := h.book.saveMark oj z.mark z.tag z.upper bank.1 row bank.2.1 l.1 no
  exact ⟨μ,Y,F,w,k,row,t,h.book.earlierAccept oj z.mark z.tag z.upper bank.1 k row
    o dt bank.2.1 l.1 no⟩

end IU13B2.Dyadic.InternalTree.Loom

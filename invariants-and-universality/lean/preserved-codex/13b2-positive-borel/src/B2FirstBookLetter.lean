import B2FirstBookRows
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

variable {C EL ER ML MR Fl Fr Bdy o : V.obj}

variable (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)

/-- A high record and a specified response on one and the same
    graph. It is legal after applying its issuer. -/
def settledLetter (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c X τ W A j i K L Q θ f n p u v m κ N β μ Y Z : V.obj) (e : a.ext.obj) :=
  recordHit a d (V.ordered p (V.ordered n v)) κ N e ∧
  moveTag V m κ p n v N ∧ a.ext.app a.F e = a.emb.j m ∧
  V.atPair K (V.ordered f m) j ∧ freshRecord G a d c X τ W A f n u v j κ N ∧
  V.mem κ μ ∧ highRow G a d X f τ W A j i L β μ Y ∧
  acceptedShift a Q m κ μ Y Z θ

include h in
theorem firstBook.letter (l : Woodin V δ) (s₀ : entrySymbol G c)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (t : entryBack a₀.emb ξ X xx yy ii ww n u v f)
    (pn : V.mem p V.omega) (e₀ : a₀.ext.mem oo a₀.ext.omega) (x : V.mem ν δ)
    (o : V.Ordinal θ) (dt : V.mem δ θ) :
    ∃ e m κ N β μ Y Z, a₀.ext.mem oo e ∧ V.mem ν κ ∧
      settledLetter G a₀ d c X τ W A₀ j i K L Q θ f n p u v m κ N β μ Y Z e ∧
      ∀ b, ¬rivalOccurrence V ξ j K L f m n κ b := by
  obtain ⟨base,β,P,bank,grow⟩ := h.rows l d₀ t
  obtain ⟨oj,_,gj,_⟩ := h.arena.large.matching
  have tj := oj.1 _ gj _ h.arena.small
  obtain ⟨a,w,vis⟩ := lengthRead.visible d₀ e₀ x l.1
  obtain ⟨e,κ,N,Z,lt,hit,fresh,r⟩ := t.prepared l s₀ d₀ base oj tj pn w bank.1
  obtain ⟨late,wide⟩ := vis _ _ hit.1 lt hit.2.2.2
  have up := h.book.admit (at_top _ _) tj (fun _ => rfl) t.1 t.2.1 hit fresh
  have clear := fun b => h.clears (β := b) (p := p) (n := n) (v := v) l.1 rfl up fresh
  obtain ⟨μ,Y,k,row⟩ := grow κ fresh.upperWidth.1
  have acc := (h.book.shiftOrRival oj r (p := p) (n := n) (v := v) rfl up bank k row o dt).resolve_right (clear β)
  exact ⟨e,_,κ,N,β,μ,Y,Z,late,wide,⟨hit,rfl,hit.2.1,up,fresh,k,row,acc⟩,clear⟩


end IU13B2.Dyadic.InternalTree.Loom

import B2DecodeImage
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



def stageRecord (V : ZFCModel.{0}) (X A I K E F : V.obj) :=
  ∃ W, V.mem W X ∧ subtreeRoster V A I K E W ∧
    ∃ R, V.mem R X ∧ subtreeDown V F W R ∧
      ∃ D, V.mem D X ∧ ∃ B, V.mem B X ∧ ∃ q, V.mem q X ∧ stageDecoding V W R D B q

theorem stageRecord.rank (h : Inaccessible V κ) (v : levels V κ H)
    (a : V.mem A (V.app H κ)) (i : V.mem I (V.app H κ))
    (s' : V.sub (V.app H κ) X) (K E F : V.obj) :
    stageRecord V X A I K E F := by
  obtain ⟨W,w⟩ := subtreeRoster.build V A I K E
  obtain ⟨R,r⟩ := subtreeDown.build V F W
  obtain ⟨D,B,q,d⟩ := stageDecoding.exists V W R
  obtain ⟨Y,y⟩ := V.cartesian A I
  have t := rank_subset_mem v (column_product h v a i y) (show V.sub W Y from by
    intro z m
    obtain ⟨f,s,u,l,k⟩ := w.1 _ m
    exact (y _).mpr ⟨_,_,l,k,u⟩)
  obtain ⟨P,p⟩ := V.cartesian W W
  have e := rank_subset_mem v (column_product h v t t p)
    (show V.sub R P from fun _ m => (p _).mpr (r.1 _ m))
  have l := rank_subset_mem v t d.1
  obtain ⟨k,b,g⟩ := rank_member_small h v t
  have u := wideTrans b h.2.2.1 v (ZFCModel.trans d.size g) d.2.2.1
  exact ⟨_,s' _ t,w,_,s' _ e,r,_,s' _ l,_,s' _ u,_,s' _ (rank_map_mem h v l u d.2.1),d⟩

theorem subtreeDown.ticket (V : ZFCModel.{0}) (f w r : Nat) :
    relativeTicket V (fun _ s => subtreeDown V (s f) (s w) (s r)) := by
  have p : relativeTicket V (fun _ s =>
      (∀ z, V.mem z (s r) → ∃ x, V.mem x (s w) ∧ ∃ y, V.mem y (s w) ∧ z = V.ordered x y) ∧
      ∀ x, V.mem x (s w) → ∀ y, V.mem y (s w) →
        (V.atPair (s r) x y ↔ ShortExtenderRead V (s f) y x false)) := by
    repeat' first | apply shortReadTicket | apply relativeTicket.atPair | apply relativeTicket.pair |
      apply relativeTicket.both | apply relativeTicket.iff | apply relativeTicket.inside |
      apply relativeTicket.hit
  apply p.congr
  intro X s
  constructor
  · rintro ⟨b,h⟩
    exact ⟨fun z m => by obtain ⟨x,t,y,u,d⟩ := b _ m; exact ⟨_,_,t,u,d⟩,
      fun x y t u => h x t y u⟩
  intro h
  exact ⟨fun z m => by obtain ⟨x,y,t,u,d⟩ := h.1 _ m; exact ⟨_,t,_,u,d⟩,
    fun x t y u => h.2 x y t u⟩

theorem stageRecord.form (V : ZFCModel.{0}) (x a i k e f : Nat) :
    relativeTicket V (fun _ s => stageRecord V (s x) (s a) (s i) (s k) (s e) (s f)) := by
  unfold stageRecord subtreeRoster subtreeCode
  repeat' first | apply stageDecoding.ticket | apply subtreeDown.ticket | apply relativeTicket.atPair |
    apply relativeTicket.map | apply relativeTicket.sub | apply relativeTicket.mem |
    apply relativeTicket.both | apply relativeTicket.iff |
    apply relativeTicket.inside | apply relativeTicket.unpair | apply relativeTicket.anyEdge |
    apply relativeTicket.hit

end IU13B2.Dyadic.InternalTree.Loom

import B2CarriedDecode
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


def reachedWord (V : ZFCModel.{0}) (D X ξ K f j m k u v : V.obj) :=
  ∃ g, V.mem g D ∧ V.sub f g ∧ V.Map g k ξ ∧
  ∃ a, V.mem a D ∧ ∃ b, V.mem b D ∧ ∃ h, V.mem h D ∧ ∃ e, V.mem e D ∧
    a = V.ordered v g ∧ b = V.ordered u a ∧ h = V.ordered k b ∧ V.mem h X ∧
    e = V.ordered g m ∧ V.atPair K e j

theorem reachedWord.ticket (V : ZFCModel.{0}) (x a t f j m k u v : Nat) :
    relativeTicket V (fun X s => reachedWord V X (s x) (s a) (s t) (s f)
      (s j) (s m) (s k) (s u) (s v)) := by
  unfold reachedWord
  repeat' first | apply relativeTicket.map | apply relativeTicket.sub | apply relativeTicket.both |
    apply relativeTicket.atPair | apply relativeTicket.some | apply relativeTicket.pair | apply relativeTicket.mem

theorem descentBook.requested
    (h : descentBook G a₀ X ξ τ W A j B K L Q)
    (p₀ : playBase G δ (V.ordered X f) τ W A) (l : Inaccessible V δ)
    (lim : firstArenaRank V X δ τ) (u₀ : V.sub (V.app a₀.H δ) D) (tr : V.isTrans D)
    (oo : V.Ordinal j) (c₀ : entrySymbol G c) (c₁ : nextSymbol G Z₂)
    (r : V.atPair L (V.ordered f (V.ordered μ Y)) β)
    (request : letterRequest V D (readKit G) c m ν p k n u v N χ z)
    (lt : V.mem χ μ) (hit : V.atPair Y Z₂ z)
    (tree : ∀ a b, V.sub a V.omega → V.sub b V.omega →
      levelTree V ξ (sectionLevels V X a b))
    (xd : V.mem X D) (kd : V.mem K D) :
    reachedWord V D X ξ K f β m k u v := by
  obtain ⟨bj,tb,r₁⟩ := h.replyLevel r
  obtain ⟨small,g,e,entry,fr⟩ := r₁.requested p₀ l a₀.levelsOk lim u₀ tr tb
    (ord_mem (ordinal_succ_native oo) bj) c₀ c₁ request lt hit
  obtain ⟨_,nw,rfl,s₁,s₂,_⟩ := request.1
  have d := V.omega_ord.1 _ (V.laws.infinity.1.2 _ nw)
  have yu : takeBits V u (V.succ n) u := fun _ => ⟨fun q => ⟨s₁ _ q,q⟩,And.right⟩
  have yv : takeBits V v (V.succ n) v := fun _ => ⟨fun q => ⟨s₂ _ q,q⟩,And.right⟩
  obtain ⟨word,act⟩ := h.reenter bj tb request.1.tag small nw yu yv
    (tree u v (fun _ y => d _ (s₁ _ y)) (fun _ y => d _ (s₂ _ y))) entry fr
  have split {x y} := @sharp_ambient_ordered_mem_fields V _ x y tr
  have hi := tr _ xd _ entry
  have mi := (split hi).2
  have lo := (split mi).2
  exact ⟨g,(split lo).2,e,word.2.2,_,lo,_,mi,_,hi,_,(split (tr _ kd _ act)).1,
    rfl,rfl,rfl,entry,rfl,act⟩

end IU13B2.Dyadic.InternalTree.Loom

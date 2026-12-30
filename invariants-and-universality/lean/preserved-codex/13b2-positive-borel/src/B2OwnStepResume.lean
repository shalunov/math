import B2OwnStepRead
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



/-- Joint rule over the whole actual book. The existing tag itself places
the old word in the parameter stock, independently of any chosen high row. -/
def bookResume (V : ZFCModel.{0}) (D : V.obj) (t : Nat → V.obj)
    (X ξ K L j c b : V.obj) :=
  ∀ f, V.mem f D → ∀ μ, V.mem μ D → ∀ Y, V.mem Y D →
  ∀ a, V.mem a D → ∀ r, V.mem r D → a = V.ordered μ Y → r = V.ordered f a →
  V.atPair L r j → resumesAt V D t X ξ K f j μ Y c b

theorem bookResume.ticket (V : ZFCModel.{0}) :
    relativeTicket V (fun D s => bookResume V D (fun n => s (n+7))
      (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6)) := by
  unfold bookResume
  iterate 5 apply relativeTicket.each
  iterate 2
    apply relativeTicket.imp
    · apply relativeTicket.pair
  apply relativeTicket.imp
  · apply relativeTicket.atPair
  unfold resumesAt
  iterate 10 apply relativeTicket.each
  apply relativeTicket.imp
  · apply relativeTicket.mem
  apply relativeTicket.imp
  · apply relativeTicket.atPair
  apply relativeTicket.imp
  · exact letterRequest.ticket V (fun n => n+22) 20 9 8 7 6 5 4 3 2 1 0
  apply reachedWord.ticket

theorem firstBook.resumes
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Inaccessible V δ) (sym : entrySymbol G c) (test : nextSymbol G Z₂)
    (a : ampleCarrier V δ a₀.H D) (r : V.isTrans D) (x : V.mem X D) (y : V.mem K D)
    (tree : ∀ a b, V.sub a V.omega → V.sub b V.omega →
      levelTree V ξ (sectionLevels V X a b)) :
    bookResume V D (readKit G) X ξ K L j c Z₂ := by
  intro f _ μ _ Y _ a' _ r' _ ea er edge
  subst a' r'
  intro m _ ν _ p _ k _ n _ u _ v _ N _ χ _ z _ lt hit req
  have ar := h.arena
  have row := (h.book.replyLevel edge).2.2
  have base : playBase G δ (V.ordered X f) τ W A₀ :=
    ⟨ar.rank,ar.lower,ar.woodin,row.pushed a₀.levelsOk hit,ar.inputs⟩
  exact h.book.requested base l h.floor a.contains r h.arena.large.matching.1
    sym test edge req lt hit tree x y


end IU13B2.Dyadic.InternalTree.Loom

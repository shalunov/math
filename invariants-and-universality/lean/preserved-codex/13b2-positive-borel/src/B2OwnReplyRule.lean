import B2OwnReplyLegal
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



def lowerRequest (V : ZFCModel.{0}) (D : V.obj) (t : Nat → V.obj) (ν Y χ z : V.obj) :=
  carriedCell V D t ν Y χ z ∧
    ∃ A, V.mem A D ∧ stageLevel V D ν A ∧
      ∀ c z, V.atPair Y c z → V.mem c (t 2) ∧ V.Map z (t 0) A

theorem lowerRequest.ticket (V : ZFCModel.{0}) (e : Nat → Nat) (n y a z : Nat) :
    relativeTicket V (fun X s => lowerRequest V X (s ∘ e) (s n) (s y) (s a) (s z)) := by
  unfold lowerRequest
  apply relativeTicket.both
  · exact carriedCell.ticket V e n y a z
  apply relativeTicket.some
  apply relativeTicket.both
  · apply stageLevel.ticket
  apply relativeTicket.eachEdge
  exact (relativeTicket.mem _ _ _).both (relativeTicket.map _ _ _ _)

def returnLaw (V : ZFCModel.{0}) (D : V.obj) (t : Nat → V.obj) (δ Q c : V.obj) :=
  ∀ ξ, V.mem ξ δ → ∀ R, V.mem R D → stageLevel V D ξ R →
  ∀ m, V.mem m R → ∀ κ, V.mem κ δ → ∀ a, V.mem a D → ∀ y, V.mem y D →
  ∀ N, V.mem N D → m = V.ordered κ a → a = V.ordered y N →
  ∀ ν, V.mem ν D → ∀ Y, V.mem Y D → ∀ χ, V.mem χ κ → ∀ z, V.mem z D →
  ∀ w, V.mem w D → w = V.ordered ν Y →
  lowerRequest V D t ν Y χ z → V.atPair N c z → V.atPair Q m w

theorem returnLaw.ticket (V : ZFCModel.{0}) :
    relativeTicket V (fun D s => returnLaw V D (fun i => s (i+3)) (s 0) (s 1) (s 2)) := by
  unfold returnLaw
  apply relativeTicket.inside
  apply relativeTicket.each
  apply relativeTicket.imp
  · apply stageLevel.ticket
  iterate 2 apply relativeTicket.inside
  iterate 3 apply relativeTicket.each
  iterate 2
    apply relativeTicket.imp
    · apply relativeTicket.pair
  iterate 2 apply relativeTicket.each
  apply relativeTicket.inside
  iterate 2 apply relativeTicket.each
  apply relativeTicket.imp
  · apply relativeTicket.pair
  apply relativeTicket.imp
  · exact lowerRequest.ticket V (fun i => i+15) 4 3 2 1
  exact (relativeTicket.atPair _ _ _ _).imp (relativeTicket.atPair _ _ _ _)

theorem firstBook.returnLawAt
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Inaccessible V δ) (cs : lowerSymbol G c)
    (a : ampleCarrier V δ a₀.H D) (tr : V.isTrans D) :
    returnLaw V D (readKit G) δ Q c := by
  intro ρ rd R _ rt m mr κ kd u _ y _ N _ em eu ν _ Y _ χ ck z _ w _ ew req hit
  subst u w
  obtain ⟨cell,A,_,v,r⟩ := req
  have nd := l.1.1.1 _ kd _ ((ord_mem l.1.1 kd).1 _ ck _ cell.1)
  have s := a₀.levelsOk
  have le := v.agrees tr (fun _ t => a.contains _ (s.mono l.1.1 (at_top _ _) nd _ t)) s l.1.1 nd
  subst A
  have eq := rt.agrees tr (fun _ t => a.contains _ (s.mono l.1.1 (at_top _ _) rd _ t)) s l.1.1 rd
  exact cs.legal h l a.contains tr (s.mono l.1.1 (at_top _ _) rd _ (eq ▸ mr)) em kd ck cell hit r


end IU13B2.Dyadic.InternalTree.Loom

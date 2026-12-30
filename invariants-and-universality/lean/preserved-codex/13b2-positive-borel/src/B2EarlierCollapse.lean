import B2EarlierBounded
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


theorem subtreeDiagonal.formula (V : ZFCModel.{0}) (a k i q f : Nat) :
    relativeTicket V (fun _ s => subtreeDiagonal V (s a) (s k) (s i) (s q) (s f)) := by
    unfold subtreeDiagonal
    repeat' first | apply relativeTicket.map | apply relativeTicket.atPair |
      apply relativeTicket.both | apply relativeTicket.eachEdge |
      apply relativeTicket.hit | apply relativeTicket.inside
    have rev : ∀ i k l n, relativeTicket V (fun _ s =>
        ∃ w, V.atPair (s i) w (s k) ∧ w = V.ordered (s l) (s n)) := by
      intro i k l n
      refine (relativeTicket.anyEdge i (C:=fun _ s w y => y = s k ∧
        w = V.ordered (s l) (s n)) ((relativeTicket.eq _ _ _).both (relativeTicket.pair _ _ _ _))).congr ?_
      intro M s
      exact ⟨fun ⟨w,y,r,t,b⟩ => ⟨_,t ▸ r,b⟩,fun ⟨w,r,b⟩ => ⟨_,_,r,rfl,b⟩⟩
    apply rev
theorem subtreeQuotient.formula (V : ZFCModel.{0}) (a t f i k e d w q : Nat) :
    relativeTicket V (fun _ s => subtreeQuotient V (s a) (s t) (s f) (s i) (s k)
      (s e) (s d) (s w) (s q)) := by
  have m : relativeTicket V (fun _ s =>
      subtreeRoster V (s a) (s i) (s k) (s e) (s w) ∧ V.Map (s q) (s w) (s t) ∧
      (∀ y, V.mem y (s t) → ∃ x, V.mem x (s w) ∧ V.atPair (s q) x y) ∧
      subtreeMembership V (s d) (s q) ∧ subtreeDiagonal V (s a) (s k) (s i) (s q) (s f)) := by
    unfold subtreeRoster subtreeCode subtreeMembership
    repeat' first | apply subtreeDiagonal.formula | apply shortReadTicket |
      apply relativeTicket.atPair | apply relativeTicket.map | apply relativeTicket.sub |
      apply relativeTicket.mem | apply relativeTicket.both | apply relativeTicket.iff |
      apply relativeTicket.inside | apply relativeTicket.unpair | apply relativeTicket.anyEdge |
      apply relativeTicket.hit | apply relativeTicket.eachEdge
  apply m.congr
  intro X s
  constructor
  · rintro ⟨c,z,u,r,b⟩
    refine ⟨c,z,?_,r,b⟩
    intro y l
    obtain ⟨x,v,h⟩ := u _ l
    exact ⟨_,v,map_at z h⟩
  intro z
  refine ⟨z.classes,z.map,?_,z.read,z.diagonal⟩
  intro y l
  obtain ⟨x,v,rfl⟩ := z.onto _ l
  exact ⟨_,v,(z.map.2 _ v).2⟩

theorem subtreeRead.formula (V : ZFCModel.{0}) (i j k l : Nat) :
    relativeTicket V (fun _ s => subtreeRead V (s i) (s j) (s k) (s l)) := by
  unfold subtreeRead
  repeat' first | apply relativeTicket.inside | apply relativeTicket.either |
    apply relativeTicket.hit | apply relativeTicket.both | apply relativeTicket.output |
    apply relativeTicket.mem | apply relativeTicket.atPair | apply relativeTicket.eachEdge |
    apply relativeTicket.imp | apply relativeTicket.eq

end IU13B2.Dyadic.InternalTree.Loom

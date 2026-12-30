import B2SectionHistoryExclude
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


structure issuedRestriction (V : ZFCModel.{0}) (C B h μ ℓ I K : V.obj) : Prop where
  source : V.isTrans C
  target : V.isTrans B
  graph : V.Map h C B
  labels : ∀ a, V.mem a I ↔ DistinctFiniteSeed V ℓ a
  pure : fixedPure V K
  critical : V.mem μ C
  domain : V.mem K C
  cover : V.sub I (V.app h K)
  jump : V.sub ℓ (V.app h μ)
  width : V.mem ℓ B
  span : NominalSpan V C B h I

theorem lowCopy.asRestriction (t : lowCopy V A B j μ ℓ I K Z P E F L q)
    (m : V.mem μ A) : issuedRestriction V A B j μ ℓ I K := by
  have a := t.bridge
  refine ⟨a.source,a.target,a.arrow.1,t.labels,?_,m,a.small,a.cover,t.jump,t.width m,t.span⟩
  intro f l x p
  obtain ⟨_,_,s⟩ := (t.tuples _).mp l
  obtain ⟨_,_,rfl⟩ := s.1 _ p
  exact ⟨_,_,rfl⟩

theorem stageMediator.blank (p₀ : stageMediator V Q Y D v π e) (w : V.mem V.omega Y) :
    rebase V Y D e V.empty := by
  have a := V.laws.infinity.1.1
  have p := actual_selected_omega_fixed p₀.lift p₀.graph.target p₀.full w
  exact ⟨p₀.graph.target,p₀.full,p₀.lift,p₀.graph.target _ w _ a,p.2 _ a,
    fun x z => (V.laws.empty_spec _ z).elim⟩

theorem fixedPure.ticket (V : ZFCModel.{0}) (k : Nat) :
    relativeTicket V (fun _ s => fixedPure V (s k)) := by
  unfold fixedPure
  apply relativeTicket.inside
  apply relativeTicket.inside
  apply relativeTicket.isPair

end IU13B2.Dyadic.InternalTree.Loom

import B2OrdinaryActual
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


def planLaw (V : ZFCModel.{0}) (P T E z G₁ K F A f : V.obj) :=
  V.mem z G₁ ∧ V.sub G₁ P ∧ V.Map F G₁ K ∧ V.Map f A G₁ ∧
  (∀ x, V.mem x A → V.mem x G₁ ∧ V.mem x T) ∧
  (∀ x, V.mem x G₁ → V.mem x T → V.mem x A) ∧
  (∀ x, V.mem x A → ∀ y, V.mem y G₁ → V.atPair f x y → V.atPair E x y) ∧
  ∀ x, V.mem x G₁ → ∀ y, V.mem y P → V.atPair E x y →
    (V.mem x T → V.atPair f x y) → V.mem y G₁ ∧
      ∀ i, V.mem i K → ∀ j, V.mem j K → V.atPair F x i → V.atPair F y j → V.mem j i

theorem planLaw.ticket (V : ZFCModel.{0}) :
    relativeTicket V (fun _ s => planLaw V (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8)) := by
  unfold planLaw
  repeat' first | apply relativeTicket.map | apply relativeTicket.atPair |
    apply relativeTicket.sub | apply relativeTicket.both | apply relativeTicket.inside |
    apply relativeTicket.imp | apply relativeTicket.mem

theorem openPlan.follow (p : openPlan V P T E z G₁ K F A f)
    (m : V.mem x G₁) (n : V.mem y P) (r : V.atPair E x y) (u : V.mem x T → V.atPair f x y) :
    V.mem y G₁ ∧ V.mem (V.app F y) (V.app F x) := by
  by_cases t : V.mem x T
  · have a := (p.turns x).mpr ⟨m,t⟩
    rw [← map_at p.policy (u t)]
    exact ⟨(p.policy.2 _ a).1,(p.lower _ a).2⟩
  exact p.opponent _ _ m t n r

theorem openPlan.law (p : openPlan V P T E z G₁ K F A f) :
    planLaw V P T E z G₁ K F A f := by
  refine ⟨p.start,p.inside,p.ranks,p.policy,fun _ h => (p.turns _).mp h,
    fun _ h t => (p.turns _).mpr ⟨h,t⟩,?_,?_⟩
  · intro i k j _ r
    rw [← map_at p.policy r]
    exact (p.lower _ k).1
  intro i k j l e a
  have u := p.follow k l e a
  refine ⟨u.1,?_⟩
  intro x _ y _ g h
  rw [← map_at p.ranks h,← map_at p.ranks g]
  exact u.2

end IU13B2.Dyadic.InternalTree.Loom

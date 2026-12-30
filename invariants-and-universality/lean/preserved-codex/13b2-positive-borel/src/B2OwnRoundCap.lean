import B2OwnRoundJoined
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


variable {X₁ j₁ i₁ B' f₁ p₂ k₂ n₂ u₂ v₂ N₂ m₂ : V.obj}


def letterBound (V : ZFCModel.{0}) (D δ K j : V.obj) :=
  ∀ f, V.mem f D → ∀ m, V.mem m D → ∀ e, V.mem e D →
    e = V.ordered f m → V.atPair K e j →
    ∃ χ, V.mem χ δ ∧ ∃ A, V.mem A D ∧ stageLevel V D χ A ∧ V.mem m A

theorem letterBound.ticket (V : ZFCModel.{0}) :
    relativeTicket V (fun D s => letterBound V D (s 0) (s 1) (s 2)) := by
  unfold letterBound
  repeat' first | apply stageLevel.ticket | apply relativeTicket.atPair |
    apply relativeTicket.each | apply relativeTicket.some | apply relativeTicket.hit |
    apply relativeTicket.both | apply relativeTicket.imp |
    apply relativeTicket.pair | apply relativeTicket.mem

theorem roundData.cap (a : roundData G a₀ D κ c Z₂ q Z₀ G₁ W₁ Z₁ d X₁ ξ γ H A' j₁ i₁ τ W A₀ B₀ β B' K L Q)
    (p : upperPath V D T i δ a₀.H)
    (hit : V.atPair (V.app i K) (V.ordered f m) (V.app i j₁)) :
    ∃ χ, V.mem χ δ ∧ ∃ A, V.mem A T ∧ stageLevel V T χ A ∧ V.mem m A := by
  have base : letterBound V D δ K j₁ := by
    rintro g _ z _ _ _ rfl b
    have u := ((a.book.book.upper _ _ _).mp b).2.1
    obtain ⟨χ,_,cd,_,mc,_⟩ := a₀.highRank a.large u p.root.large.2.1
    exact ⟨χ,cd,_,p.root.contains _ (column_level a₀.levelsOk cd),
      stageLevel.inLarger p.root.large a₀.levelsOk cd p.root.contains,mc⟩
  have z : letterBound V T (V.app i δ) (V.app i K) (V.app i j₁) :=
    ((innerEmbedding.ofFull p.arrow p.source p.target).read (letterBound.ticket V)
      (push δ (push K (V.env j₁))) (by rintro (_|_|_); exact p.height; exact a.tags; exact a.j)).mp base
  rw [p.fixed] at z
  have split {x y} := @sharp_ambient_ordered_mem_fields V _ x y p.target
  have b := (split (p.target _ (p.arrow.1.2 _ a.tags).1 _ hit)).1
  exact z _ (split b).1 _ (split b).2 _ b rfl hit

end IU13B2.Dyadic.InternalTree.Loom

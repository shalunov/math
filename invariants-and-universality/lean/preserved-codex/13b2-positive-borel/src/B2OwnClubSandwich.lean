import B2OwnClubMono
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


def wideMark (V : ZFCModel.{0}) (κ f B : V.obj) :=
  V.sub B κ ∧ V.mem V.omega B ∧
    (∀ y, V.mem y κ → V.mem V.omega y → shiftClosed V y → closesGraph V f y → V.mem y B) ∧
    ∀ y, V.mem y B → y = V.omega ∨ V.mem V.omega y ∧
      (closesGraph V f y ∨ ∃ t x g, V.mem t κ ∧ closesGraph V f t ∧ V.mem x t ∧ shiftGraph V t x y g)

theorem shiftGraph.below (p : shiftGraph V i a y f) (o : V.Ordinal κ) (d : V.mem i κ)
    (v : V.mem y κ) : i = y ∨ V.mem i y :=
  (o.2.2 _ _ d v).elim Or.inl (fun l => .inr (l.resolve_right p.above))

theorem wideMark.limit (w : wideMark V κ f B) (h : Inaccessible V κ)
    (u : omegaOneGood V κ) (m : V.Map f κ κ) (t : markTower V κ B F X) :
    ∀ a, V.mem a κ → ∃ b, V.mem b B ∧ ¬V.mem b a := by
  intro a d
  have o := h.1.1
  obtain ⟨b,e,r,k,g⟩ : ∃ b, V.mem b κ ∧ V.mem a b ∧ V.mem V.omega b ∧
      shiftClosed V b ∧ closesGraph V f b := by
    rcases o.2.2 _ _ d h.2.1 with v|v|v
    · obtain ⟨b,e,r,y⟩ := u.close_above h t m d
      exact ⟨b,e,r,v ▸ r,y⟩
    · obtain ⟨b,e,r,y⟩ := u.close_above h t m h.2.1
      exact ⟨b,e,o.2.1 _ e _ r _ v,r,y⟩
    obtain ⟨b,e,r,y⟩ := u.close_above h t m d
    exact ⟨b,e,r,o.2.1 _ e _ r _ v,y⟩
  exact ⟨_,w.2.2.1 _ e k g.1 g.2,fun s => not_self (o.2.1 _ e _ r _ s)⟩

end IU13B2.Dyadic.InternalTree.Loom

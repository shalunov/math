import B2OwnClubTransfer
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


theorem wideMark.reflect (w : wideMark V κ f B) (h : Inaccessible V κ) (u : omegaOneGood V κ)
    (m : V.Map f κ κ) (t : markTower V κ B F X) (q : goodMarkedSet V κ B X J)
    (v : V.mem j J) (non : j ≠ V.empty) :
    V.mem V.omega j ∧ shiftClosed V j ∧ closesGraph V f j := by
  have o := h.1.1
  have jj := q.ordinals _ v
  have oj := ord_mem o jj
  have b := (q.cuts _ v).minimal oj V.omega_ord non (t.ordIn h.2.1) w.2.1
    (fun _ e => (w.2.2.2 _ e).imp id And.left)
  refine ⟨b,t.closed jj (q.cuts _ v),?_⟩
  intro x r y z
  have l (i) (r : V.mem i j) (d : V.omega = i ∨ V.mem V.omega i) (e : x = i ∨ V.mem x i) :
      V.mem y j := by
    obtain ⟨k,a,t,g⟩ := w.high h u m t q v r d
    exact oj.1 _ a _ (g x (e.elim (fun e => e.symm ▸ t) (oj.2.1 _ a _ t _)) y z)
  rcases oj.2.2 _ _ b r with e|e|e
  · exact l _ r (.inl e) (.inl rfl)
  · exact l _ r (.inr e) (.inl rfl)
  exact l _ b (.inl rfl) (.inr e)

end IU13B2.Dyadic.InternalTree.Loom

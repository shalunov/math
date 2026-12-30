import B2RegularGame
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



def stageLevel (V : ZFCModel.{0}) (X α A : V.obj) :=
  ∃ b, V.mem b X ∧ ∃ Y, V.mem Y X ∧ ∃ H, V.mem H X ∧
    b = V.succ α ∧ rowLevels V X b Y H ∧ V.atPair H α A

theorem stageLevel.ticket (V : ZFCModel.{0}) (i j : Nat) :
    relativeTicket V (fun X s => stageLevel V X (s i) (s j)) := by
  unfold stageLevel
  iterate 3 apply relativeTicket.some
  exact relativeTicket.both (relativeTicket.succ _ _ _) (relativeTicket.both
    (rowLevels.ticket V 2 1 0) (relativeTicket.atPair _ _ _ _))

theorem stageLevel.image (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (m : V.mem α X) (t : V.mem A X) :
    stageLevel V X α A ↔ stageLevel V Y (V.app j α) (V.app j A) :=
  (innerEmbedding.ofFull e a b).read (stageLevel.ticket V 0 1) (push α (V.env A))
    (by rintro (_|_); exact m; exact t)

theorem stageLevel.rank (h : Inaccessible V κ) (v : levels V κ H) (b : V.mem β κ) :
    stageLevel V (V.app H κ) β (V.app H β) := by
  obtain ⟨L,l⟩ := v.restrict h.1.1 b
  have o := ord_mem h.1.1 b
  have r : rowLimit V κ H := ⟨h.1.1,v,h.2.1,fun _ => inaccessible_succ_mem h⟩
  obtain ⟨Y,y,m,t⟩ := r.localGraph b l
  rw [v.agree l h.1.1 (below_top b) (at_top _ _)]
  exact ⟨_,v.ordinals h.1.1 (at_top _ _) _ (inaccessible_succ_mem h b),_,y,_,m,rfl,
    rowLevels.make _ o l t,(t.2 _ (at_top _ _)).2⟩


end IU13B2.Dyadic.InternalTree.Loom

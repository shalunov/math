import B2OwnSliceLimit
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


structure markedRoom (V : ZFCModel.{0}) (B X : V.obj) (s : Nat → V.obj) (K : V.obj) : Prop where
  grammar : SharpEMGrammarAt V B s K
  domain : SharpEMNameDomain V B s X
  probe : sharpClassSat V.mem (fun z => V.mem z X) s sharpEMCondensationProbe

variable (h : Inaccessible V κ) (v : levels V κ H)
local notation "W₁" => rankModel h v

theorem markedRoom.source (q : omegaOneGood V κ) {γ B : (W₁).obj}
    (o : (W₁).Ordinal γ) (a : (W₁).sub B γ)
    (l : relativeLast V (sharpMarkedDefBase V B.val) κ X) :
    ∃ s K, markedRoom V B.val X s K := by
  obtain ⟨i,oi,lim,wi,gi⟩ := small_mark_limit h v q o
  obtain ⟨U,lev,_,au,sub,_⟩ := sharp_actual_em_history_level a oi gi
  have wu := sub _ wi
  obtain ⟨w,P,T,p,c,g⟩ := sharp_actual_em_padded_grammar W₁ B
  have slots := sharp_actual_em_limit_slots oi lim lev wu au p c g
  obtain ⟨K,k,ku⟩ := sharp_actual_em_limit_rank oi lim lev wu p c g
  have sc (n) : sharpLiteralConstructible W₁ B (w n) := ⟨_,_,oi,lev,slots n⟩
  have t := sharp_actual_em_old_probe k sc ⟨_,_,oi,lev,ku⟩
  have b := (RankSets.sub_iff h v _ _).mp a
  have y := ordinal_in_actual_rank h.1.1 v (at_top _ _) ((RankSets.ordinal_iff h v γ).mp o) γ.property
  obtain ⟨tr,am,d,_⟩ := sharp_actual_em_history_mark b h.1.1 y l
  have wm := d _ h.2.1
  have n : ¬ ∃ j, V.mem j κ ∧ κ = V.succ j := by
    obtain ⟨F,r,f⟩ := l
    exact (show markTower V κ B.val F X from ⟨h.2.2.1,h.2.1,r,f⟩).limit
  exact ⟨_,_,grammar_at_rank h v p c k,⟨tr,sharp_actual_em_limit_closure h.1.1 n l wm,
    am,wm,fun j => (sharp_actual_rank_constructible_is_ambient_limit h v B (w j) X l).mp (sc j)⟩,
    (cutoff_truth h v B X l w _).mp t⟩

end IU13B2.Dyadic.InternalTree.Loom

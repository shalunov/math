import B2FoldTruthActual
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


theorem rowLimit.level (r : rowLimit V θ H) (w : V.mem β θ) :
    stageLevel V (V.app H θ) β (V.app H β) := by
  obtain ⟨L,l⟩ := r.levelsOk.restrict r.ord w
  have o := ord_mem r.ord w
  obtain ⟨Y,y,m,t⟩ := r.localGraph w l
  rw [r.levelsOk.agree l r.ord (below_top w) (at_top _ _)]
  exact ⟨_,r.levelsOk.ordinals r.ord (at_top _ _) _ (r.next _ w),_,y,_,m,rfl,
    rowLevels.make _ o l t,(t.2 _ (at_top _ _)).2⟩

theorem rowLimit.identify (r : rowLimit V θ H) (w : V.mem β θ)
    (d : stageLevel V (V.app H θ) β D) : D = V.app H β := by
  obtain ⟨_,_,Y,t,L,_,rfl,l,e⟩ := d
  have u := rowLevels.read r.levelsOk r.ord t (ord_mem r.ord w) l
  exact (map_at l.1 e).symm.trans
    (r.levelsOk.agree u r.ord (below_top w) (at_top _ _)).symm

theorem rowLimit.tower (r : rowLimit V θ H) : stageTower V (V.app H θ) := by
  intro β m o
  have b := ordinal_in_actual_rank r.ord r.levelsOk (at_top _ _) o m
  refine ⟨_,column_level r.levelsOk b,r.level b,r.levelsOk.trans r.ord (below_top b),
    fun _ _ w => r.identify b w,?_⟩
  intro α u B _ h
  rw [r.identify (r.ord.1 _ b _ u) h]
  exact (r.levelsOk.2 _ (below_top b) _).mpr ⟨_,u,fun _ a => a⟩

theorem stageLevel.bounded (V : ZFCModel.{0}) (x i j : Nat) :
    relativeTicket V (fun _ s => stageLevel V (s x) (s i) (s j)) := by
  unfold stageLevel rowLevels
  repeat' first | apply relativeTicket.map | apply relativeTicket.sub | apply relativeTicket.both |
    apply relativeTicket.inside | apply relativeTicket.hit | apply relativeTicket.iff |
    apply relativeTicket.mem | apply relativeTicket.atPair | apply relativeTicket.succ |
    apply relativeTicket.imp

end IU13B2.Dyadic.InternalTree.Loom

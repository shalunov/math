import B2RegularLevels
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



theorem stageLevel.root (h : Inaccessible V κ) (v : levels V κ H)
    (o : V.Ordinal α) (m : V.mem α (V.app H κ)) : V.mem α κ := by
  obtain ⟨a,x,e⟩ := rank_member_small h v m
  exact (V.ord_compare o h.1.1).resolve_left fun s' =>
    smaller h.1 x (ZFCModel.trans (sub_bound s') e)

theorem stageLevel.identify (h : Inaccessible V κ) (v : levels V κ H)
    (b : V.mem β κ) (y : stageLevel V (V.app H κ) β A) : A = V.app H β := by
  obtain ⟨_,_,Y,t,L,_,rfl,l,e⟩ := y
  have w := rowLevels.read v h.1.1 t (ord_mem h.1.1 b) l
  exact (map_at l.1 e).symm.trans (v.agree w h.1.1 (below_top b) (at_top _ _)).symm

def stageTower (V : ZFCModel.{0}) (X : V.obj) :=
  ∀ β, V.mem β X → V.Ordinal β →
    ∃ A, V.mem A X ∧ stageLevel V X β A ∧ V.isTrans A ∧
      (∀ B, V.mem B X → stageLevel V X β B → B = A) ∧
      ∀ α, V.mem α β → ∀ B, V.mem B X → stageLevel V X α B → V.mem B A

theorem stageTower.ticket (V : ZFCModel.{0}) :
    relativeTicket V (fun X _ => stageTower V X) := by
  unfold stageTower
  apply relativeTicket.each
  apply relativeTicket.imp
  · exact relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
  unfold IU16410.Sets.isTrans
  repeat' first | apply stageLevel.ticket | apply relativeTicket.inside |
    apply relativeTicket.each | apply relativeTicket.some | apply relativeTicket.imp |
    apply relativeTicket.eq | apply relativeTicket.mem |
    apply relativeTicket.both

theorem stageTower.rank (h : Inaccessible V κ) (v : levels V κ H) :
    stageTower V (V.app H κ) := by
  intro β m o
  have b := stageLevel.root h v o m
  refine ⟨_,column_level v b,stageLevel.rank h v b,v.trans h.1.1 (below_top b),
    fun _ _ w => stageLevel.identify h v b w,?_⟩
  intro α l B _ z
  rw [stageLevel.identify h v (h.1.1.1 _ b _ l) z]
  exact (v.2 β (below_top b) _).mpr ⟨_,l,fun _ e => e⟩


end IU13B2.Dyadic.InternalTree.Loom

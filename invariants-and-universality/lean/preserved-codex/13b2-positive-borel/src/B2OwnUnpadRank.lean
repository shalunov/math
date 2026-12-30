import B2OwnUnpadLift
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


theorem inspection.at_points (r : inspection V κ H γ β B X Y K J U N Z F T π L A s t)
    (f : pointRange V κ π L I) (d : V.mem i I) (e : V.mem j I) (ij : V.mem i j)
    (l : relativeLast V (sharpMarkedDefBase V B) i W)
    (l' : relativeLast V (sharpMarkedDefBase V B) j W') {C C' S S' : V.obj}
    (u : sharpEMTicketFrame V B W C E S) (v : sharpEMTicketFrame V B W' C' E' S')
    (q : V.mem c C) (h : V.mem a E) :
    V.atPair S c a ↔ V.atPair S' c a := by
  obtain ⟨_,x,rfl⟩ := f.hit i d
  obtain ⟨_,y,rfl⟩ := f.hit j e
  refine r.ticket_vertical x y ((r.increasing x y).mp ij) l l' u v q ?_
  obtain ⟨_,_,_,m,rfl,rfl,rfl⟩ := u
  exact (m _).mp h

variable (h : Inaccessible V κ) (v : levels V κ H)
local notation "W₁" => rankModel h v

theorem inspection.rank_vertical {γ B : (W₁).obj}
    (r : inspection V κ H γ.val β B.val X Y K J U N Z F T π L A s t) (f : pointRange V κ π L I) :
    verticalClass W₁ B (fun i => V.mem i.val I) := by
  intro i j a b ij U O C E S W R D F T e d c z m n
  exact r.at_points f a b ij (upper_last h v (sharp_actual_em_order_last e.1.2))
    (upper_last h v (sharp_actual_em_order_last d.1.2))
    (rank_ticket_upper h v e.2) (rank_ticket_upper h v d.2)
    (c := c.val) (a := z.val) m n

theorem inspection.rank_horizontal {γ B : (W₁).obj}
    (r : inspection V κ H γ.val β B.val X Y K J U N Z F T π L A s t) (f : pointRange V κ π L I) :
    tupleClass W₁ B (fun i => V.mem i.val I) := by
  intro j dj W O C E S u i di ij n w z y g k a b m l e c q
  exact r.ticket_tuples f di dj ij (upper_last h v (sharp_actual_em_order_last u.1.2))
    (rank_ticket_upper h v u.2) (c := c.val) q w (rank_later_upper h v g) (rank_later_upper h v k)
    ((RankSets.map_iff h v _ _ _).mp m) ((RankSets.map_iff h v _ _ _).mp l)
    (e.upper h v m l g.1 k.1)

end IU13B2.Dyadic.InternalTree.Loom

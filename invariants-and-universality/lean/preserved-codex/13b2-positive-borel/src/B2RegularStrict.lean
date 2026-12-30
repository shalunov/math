import B2RegularSegments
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



theorem stageTower.compare (t : stageTower V X) (h : V.mem β X) (o : V.Ordinal β)
    (a : V.mem A X) (b : stageLevel V X β A) (e : V.mem α β)
    (x : V.mem B X) (y : stageLevel V X α B) : V.mem B A := by
  obtain ⟨Z,_,_,_,u,r⟩ := t _ h o
  rw [u _ a b]
  exact r _ e _ x y

theorem stageTower.same (t : stageTower V X) (h : V.mem β X) (o : V.Ordinal β)
    (a : V.mem A X) (b : stageLevel V X β A)
    (x : V.mem B X) (y : stageLevel V X β B) : B = A := by
  obtain ⟨Z,_,_,_,u,_⟩ := t _ h o
  exact (u _ x y).trans (u _ a b).symm

theorem stageSegments.strict (s' : stageSegments V L U α D)
    (d : fixedDrop V L I J U α) (p : fixedFrame V L I J U F)
    (q : ∀ n, V.mem n V.omega → stageTower V (V.app L n))
    (kw : V.mem k V.omega) (nw : V.mem n V.omega)
    (lt : V.atPair I k n) (a : StageArrow V J k n j) :
    V.mem (V.app D n) (V.app j (V.app D k)) := by
  have e := p.diagram.admissible _ _ _ kw nw (.inr lt) a
  have x := p.diagram.ranks _ kw
  have y := p.diagram.ranks _ nw
  have b := d.2.1 _ kw
  have r := s'.2 _ kw
  have w := s'.2 _ nw
  exact (q _ nw).compare (e.1.2 _ b.1).1 (e.map_ordinal y b.1 b.2) (e.1.2 _ r.1).1
    ((stageLevel.image e x y b.1 r.1).mp r.2.1) (d.2.2 _ _ _ kw nw lt a) w.1 w.2.1


end IU13B2.Dyadic.InternalTree.Loom

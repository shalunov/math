import B2SectionDropLevel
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


theorem stageMediator.namedLevel (u₂ : stageMediator V Q Y D v₀ π e)
    (r : regularClosure V D V.omega) (d : V.mem ℓ Y) (o : V.Ordinal ℓ)
    (w : Inaccessible V (V.app e ℓ))
    (a : V.mem E D) (z : stageLevel V D (V.app e ℓ) E) :
    widthGuard V Y V.omega ℓ ∧ ∃ Z₀, V.mem Z₀ Y ∧ stageLevel V Y ℓ Z₀ ∧ V.app e Z₀ = E := by
  have l := u₂.regular r
  have p := innerEmbedding.ofFull u₂.lift u₂.graph.target u₂.full
  have m : widthGuard V D (V.app e V.omega) (V.app e ℓ) := by
    rw [p.sameOmega l.1 r.1]
    exact widthGuard.down w _
  obtain ⟨Z₀,u₀,l₀,_⟩ := l.2.2.2.1 _ d o
  have g := (stageLevel.image u₂.lift u₂.graph.target u₂.full d u₀).mp l₀
  exact ⟨(p.read (widthGuard.ticket V 0 1) (push V.omega (V.env ℓ))
    (by rintro (_|n); exact l.1; exact d)).mpr m,_,u₀,l₀,
    r.2.2.2.1.unique (u₂.lift.1.2 _ d).1 w.1.1 (u₂.lift.1.2 _ u₀).1 g a z⟩

theorem stagePreparation.firstRank (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β)
    (kw : V.mem k V.omega) (nw : V.mem n V.omega)
    (lt : V.atPair I k n) (ar : StageArrow V J k n j)
    (w : V.mem ℓ (V.app α n)) (t : V.Ordinal ℓ)
    (a : V.mem E (V.app L n)) (l : stageLevel V (V.app L n) ℓ E) :
    V.mem E (V.app j (V.app D k)) ∧ stageLevel V (V.app j (V.app D k)) ℓ E := by
  have r := s₃.margin h v x o bw kw nw lt ar
  obtain ⟨C,d,g,p,_,q⟩ := r.lowerRank _ w t
  have u := s₃.collapsed.copy.placed.tree
  have m := u.diagram.ranks _ nw _ (s₃.collapsed.original.1.2.1 _ nw).1 _ w
  obtain rfl := (u.towers h v x nw).unique m t a l d g
  exact ⟨r.trans _ r.strict _ p,q⟩

end IU13B2.Dyadic.InternalTree.Loom

import B2StrictCopyOperations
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


theorem stagePreparation.strictImage (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β)
    (kw : V.mem k V.omega) (nw : V.mem n V.omega)
    (lt : V.atPair I k n) (a : StageArrow V J k n j) :
    strictCarrier V (V.app j (V.app D k)) := by
  have r := s₃.collapsed.copy.placed.tree
  have e := innerEmbedding.ofFull (r.diagram.admissible _ _ _ kw nw (.inr lt) a)
    (r.diagram.ranks _ kw) (r.diagram.ranks _ nw)
  have g := s₃.margin h v x o bw kw nw lt a
  exact ⟨g.trans,g.closure,(e.read (restrictionRules.bounded V 0) (V.env (V.app D k))
    (fun _ => (s₃.full.2 _ kw).1)).mp (s₃.strictAt h v x o bw kw).operations⟩

theorem innerEmbedding.width (e : innerEmbedding V X Y j) (c : strictCarrier V Y)
    (m : V.mem k X) (w : Inaccessible V (V.app j k)) :
    V.Ordinal k ∧ widthGuard V X V.omega k := by
  have x := (c.pull e m).close.1
  have d : relativeTicket V (fun _ s => V.Ordinal (s 0)) :=
    relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
  have v : widthGuard V Y (V.app j V.omega) (V.app j k) := by
    rw [e.sameOmega x c.close.1]
    exact widthGuard.down w Y
  exact ⟨(e.read d (V.env k) (fun _ => m)).mpr w.1.1,
    (e.read (widthGuard.ticket V 0 1) (push V.omega (V.env k))
      (by rintro (_|n); exact x; exact m)).mpr v⟩

end IU13B2.Dyadic.InternalTree.Loom

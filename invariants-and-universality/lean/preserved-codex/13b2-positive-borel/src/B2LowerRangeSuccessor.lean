import B2LowerRangeShared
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


variable {s₁ : returnData V} {C C' M₁ M₂ : V.obj}

theorem stagePreparation.successorSegment
    (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β)
    (kw : V.mem k V.omega) (nw : V.mem n V.omega) (mw : V.mem m V.omega)
    (lt : V.atPair I k n) (a : StageArrow V J k n j)
    (u₁ : stageMediator V (V.app Q k) X (V.app D k) u (V.app R k) c)
    (u₂ : stageMediator V (V.app Q m) Y (V.app D m) v₀ (V.app R m) e)
    (l₀ : s₁.base C μ ℓ) (cm : V.mem C X) (cm' : V.mem s₁.B Y) (im : V.mem s₁.I Y)
    (em : V.mem η X) (oη : V.Ordinal η) (we : widthGuard V X V.omega η) (le : stageLevel V X η C)
    (img : V.app j (V.app c C) = V.app e s₁.B)
    (labels : V.mem (V.app e s₁.I) A)
    (d : NominalSpan V (V.app L k) (V.app L n) j (V.app e s₁.I))
    (agree : ∀ z, V.mem z C → V.app j (V.app c z) = V.app e (V.app s₁.f z)) :
    ∃ b A' T' p i' g₁ Z t, (∀ z, V.mem z X → V.app b z = V.app j (V.app c z)) ∧
      sameLower s₁ X (V.app j (V.app D k)) b Y (V.app D m) e C μ ℓ η A' T' p i' g₁ ∧
      representedSegment V T' g₁ (V.app D n) (V.app Q n) (V.app R n) Z t ∧
      ∀ x, V.mem x (V.app Q n) → V.mem (V.app (V.app R n) x) (V.app e s₁.B) →
        V.mem x (V.app Q m) ∧ V.mem (V.app v₀ x) s₁.B ∧ V.app t x = V.app v₀ x := by
  obtain ⟨_,_,_,_,_,_,eq,r⟩ := s₃.originalSpan h v x o bw kw nw mw lt a u₁ u₂ l₀ cm cm' im
    em oη we le img agree
  obtain ⟨_,_,d₁⟩ := s₃.represented kw nw mw lt a u₁ u₂ r eq labels h v x o bw d
  exact ⟨_,_,_,_,_,_,_,_,eq,r,d₁,fun _ => s₃.sharedLift nw mw u₂ r d₁⟩

end IU13B2.Dyadic.InternalTree.Loom

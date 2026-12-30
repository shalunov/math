import B2SubtreeCut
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


theorem fixedFrame.atRank (d : fixedFrame V L I J U F)
    (h : Inaccessible V κ) (v : IU13B1.Large.levels V κ H)
    (x : V.app L V.empty = V.app H κ) (kw : V.mem k V.omega) :
    innerGround V (V.app L k) ∧ innerRule V (V.app L k) (innerFiber V) := by
  have z := V.laws.infinity.1.1
  obtain ⟨i,a⟩ := d.diagram.arrow _ _ z kw (d.root _ kw)
  have r := d.diagram.admissible _ _ _ z kw (d.root _ kw) a
  rw [x] at r
  have t := d.diagram.ranks _ kw
  have p : innerRule V (V.app H κ) (innerFiber V) := by
    apply innerRule.rank v
    unfold innerFiber; sets16410
  exact ⟨innerGround.image h v r t,
    p.move (innerFiber.ticket V) (innerEmbedding.ofFull r (v.trans h.1.1 (at_top _ _)) t)
      (rank_omega_mem h v)⟩

theorem fixedLevels.surround {J' : V.obj} (p : fixedLevels V L I J U F Q L')
    (h : Inaccessible V κ) (v : IU13B1.Large.levels V κ H)
    (x : V.app L V.empty = V.app H κ) (a : Inaccessible V η)
    (b : IU13B1.Large.levels V η W) (y : Q = V.app W η)
    (g : OriginalTreeDiagram V L' I J' F') (kw : V.mem k V.omega) :
    innerSurround V (V.app L k) (V.app L' k) := by
  have d := p.frame
  have t : fixedFrame V L' I J' (V.sUnion U) F' :=
    ⟨p.domain,g,d.forward,d.trans,d.pred,d.root⟩
  obtain ⟨w,r⟩ := d.atRank h v x kw
  have z := (t.atRank a b (p.start.trans y) kw).1
  have u : fixedClosed V (V.app L V.empty) Q := y.symm ▸ fixedClosed.rank a b _
  have m : V.mem V.omega Q := y.symm ▸ rank_omega_mem a b
  exact ⟨w,z,p.inside _ kw,r,(p.closed u m kw).1⟩

end IU13B2.Dyadic.InternalTree.Loom

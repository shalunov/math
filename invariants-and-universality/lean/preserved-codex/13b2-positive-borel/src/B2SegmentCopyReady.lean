import B2SegmentCopySecond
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


variable {c₁' : returnData V} {p' : V.obj}

theorem stagePreparation.retainReturn
    (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : Inaccessible V σ) (v : levels V σ H) (x : V.app L V.empty = V.app H σ)
    (b : Inaccessible V β) (nw : V.mem n V.omega)
    (d : c₁'.base Z k w) (e₁ : V.mem w β) (hw : Inaccessible V w)
    (g : ∀ z ∈ c₁'.values w, V.mem z A) (ax : V.mem Z (V.app L V.empty)) (kx : V.mem k Z)
    (s₂ : c₁'.edge (V.app L V.empty) Z k w (V.app L n) i' W' p')
    (cnt : c₁'.dropped (V.app L V.empty) (V.app L n) i' Z k w f u (V.app D V.empty) Y
      (V.app Q n) (V.app R n) (V.app D n)) :
    ∃ Y' v c S C, V.mem Y' Y ∧ retainedChart V (V.app Q n) Y' (V.app D n) v (V.app R n)
        c (V.app f w) u S C ∧ V.app c (lowered V f u w) = w ∧ V.mem S (V.app f c₁'.B) ∧
      stageLevel V (V.app f (V.app L n)) (V.app f w) S := by
  obtain ⟨T₀,i₀,W₀,p₀,ed,_,_,c⟩ := cnt
  have cp := s₃.collapsed.copy
  have m := cp.placed
  have qm := (s₃.small.2 _ nw).1
  rw [m.read nw] at qm
  have a := s₃.collapsed.original.1.2.1 _ nw
  have wt := lowCopy.width d kx
  have ba := g c₁'.B (by simp [returnData.values,lowData])
  have wa := g w (by simp [returnData.values,lowData])
  have bt : V.mem c₁'.B (V.app L n) := by rw [s₂.2.image]; exact (s₂.1.arrow.1.2 _ ax).1
  exact c.retain h v x ed.1.arrow ed.1.target s₂.1.arrow s₂.1.target
    (s₃.full.2 _ V.laws.infinity.1.1).1 (s₃.full.2 _ nw).2.1 a.1 a.2 hw
    (s₃.aboveWidth nw b.1.1 e₁) (s₃.collapsed.original.2 _ nw).1 (s₃.full.2 _ nw).2.2 qm
    (m.hull.trans (m.nodes nw) s₂.1.target) ((m.hull.c.reflects wa ba).mpr wt)
    ((cp.nodes _ nw).elementary m.hull (m.nodes nw))
    ((cp.nodes _ nw).read m.hull wa (s₂.1.target _ bt _ wt) (m.nodes nw))

end IU13B2.Dyadic.InternalTree.Loom

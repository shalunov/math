import B2RegularFoldNested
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


variable {s₁ : returnData V} {C M₁ M₂ n₁ p' : V.obj}

theorem stagePreparation.nest
    (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : Inaccessible V σ) (v : levels V σ H) (x : V.app L V.empty = V.app H σ)
    (b : Inaccessible V β) (y : levels V δ W) (o : V.Ordinal δ) (sd : V.mem σ δ)
    (bs : V.mem β σ) (a : Inaccessible V η) (m : V.mem η ℓ) (lb : V.mem ℓ β)
    (nw : V.mem n V.omega) 
    (d : s₁.base (V.app W η) k w) (e₁ : V.mem w β) (hw : Inaccessible V w)
    (g : ∀ z ∈ s₁.values w, V.mem z A) (km : V.mem k η)
    (s₂ : s₁.edge (V.app L V.empty) (V.app W η) k w (V.app L n) i' W' p')
    (lt : V.atPair I V.empty n) (ar : StageArrow V J V.empty n i') (ca : V.mem C A)
    (ct : V.mem C (V.app L n)) (hc : stageLevel V (V.app L n) w C)
    (prev : retainedChart V (V.app Q n) Y' (V.app D n) z (V.app R n) c (V.app f w) u (V.app f C) (lowered V f u C))
    (cnt : s₁.dropped (V.app L V.empty) (V.app L n) i' (V.app W η) k w f u (V.app D V.empty) N
      (V.app Q n) (V.app R n) (V.app D n)) :
    s₁.nested (V.app L V.empty) (V.app L n) i' (V.app W η) k w f u (V.app D V.empty) N
      (V.app Q n) (V.app R n) (V.app D n) C := by
  have cp := s₃.collapsed.copy
  have t := cp.placed
  have qm := (s₃.small.2 _ nw).1
  rw [t.read nw] at qm
  have z := s₃.collapsed.original.1.2.1 _ nw
  have es := h.1.1.1 _ bs _ (b.1.1.1 _ lb _ m)
  have base := y.agree v o (below_top sd) (below_top es)
  have eh : V.mem η (V.app L V.empty) := x.symm ▸ v.ordinals h.1.1 (at_top _ _) _ es
  have ax : V.mem (V.app W η) (V.app L V.empty) := by rw [x,base]; exact column_level v es
  have la : stageLevel V (V.app L V.empty) η (V.app W η) := by
    rw [x,base]; exact stageLevel.rank h v es
  have sv : segmentTower V (V.app L V.empty) V.omega := x.symm ▸ segmentTower.rank h v
  have wb := lowCopy.width d (y.ordinals o (below_top (o.1 _ sd _ es)) _ km)
  obtain ⟨_,cb,_⟩ := s₂.innerLevel sv a eh ax la wb hw.1.1 ct hc
  have bv : s₁.B ∈ s₁.values w := by simp [returnData.values,lowData]
  have ba := g _ bv
  have wa := g w (by simp [returnData.values,lowData])
  have ma := s₃.margin h v x b.1.1 b.2.1 V.laws.infinity.1.1 nw lt ar
  have wt := s₃.aboveWidth nw b.1.1 e₁
  exact cnt.nest (s₃.full.2 _ V.laws.infinity.1.1).1 s₂.1.target ma
    (t.tree.towers h v x nw) (s₂.1.target _ z.1 _ wt) hw wt qm
    (t.hull.trans (t.nodes nw) s₂.1.target) ((t.hull.c.reflects wa ba).mpr wb) ct hc
    ((t.hull.c.reflects ca ba).mpr cb) (t.hull.trans ba s₂.2.target)
    ((cp.nodes _ nw).read t.hull ca ct (t.nodes nw)) prev

end IU13B2.Dyadic.InternalTree.Loom

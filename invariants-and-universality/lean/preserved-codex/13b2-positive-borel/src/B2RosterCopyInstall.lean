import B2RosterCopyPosition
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


variable {c₁' : returnData V} {g₀ n₂ R₀ p' : V.obj}

def returnData.counted (s : returnData V) (X T' i' A k w f u D Y Q π Z₃ : V.obj) :=
  ∃ T i W p, (s.lower f u).edge X A k (lowered V f u w) T i W p ∧
    smallTransfer V T (lowered V f u w) Y ∧
    (∃ j, Elementary V D (V.app i D) j ∧
        (∀ x, V.mem x D → V.app j x = V.app i x) ∧
        V.isTrans (V.app i D) ∧ V.app j A = lowered V f u s.B ∧
        (∀ x, V.mem x A → V.app j x = V.app (lowered V f u s.f) x) ∧
        V.sub (lowered V f u w) (V.app j k) ∧ smallTransfer V (V.app i D) (lowered V f u w) Y) ∧
    countedPosition V X T T' i i' f π u s.B D Q Z₃

theorem stagePreparation.placeChart
    (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : Inaccessible V σ) (v : levels V σ H) (x : V.app L V.empty = V.app H σ)
    (b : Inaccessible V β) (y : levels V δ W) (o : V.Ordinal δ) (bd : V.mem β δ)
    (t : Inaccessible V η) (a : V.mem η ℓ) (l : V.mem ℓ β)
    (nw : V.mem n V.omega)
    (d : c₁'.base (V.app W η) k w) (e₁ : V.mem w β)
    (m : ∀ z ∈ c₁'.values w, V.mem z (V.app L n))
    (g : ∀ z ∈ c₁'.values w, V.mem z A)
    (p : pinnedCompression V L f Q D i n W ℓ β j Y u e)
    (r : ∀ z, V.mem z A → V.mem z (V.app D n) → carried V Y e f u z)
    (nw₂ : V.mem n₂ V.omega) (pair : V.atPair I V.empty n₂) (ar : StageArrow V J V.empty n₂ i')
    (s₂ : c₁'.edge (V.app L V.empty) (V.app W η) k w (V.app L n₂) i' W' p')
    (pick : entryPick V (V.app L n₂) c₁'.I W' p' R₀) (ra : V.mem R₀ A)
    (ax : V.mem (V.app W η) (V.app L V.empty))
    (closed : omegaRosterClosed V c₁'.B)
    (start : c₁'.newArrow f u (V.app L V.empty) (V.app D V.empty) Y (V.app W η) k w) :
    c₁'.counted (V.app L V.empty) (V.app L n₂) i' (V.app W η) k w f u (V.app D V.empty) Y
      (V.app Q n₂) (V.app R n₂) (V.app D n₂) := by
  have la := b.1.1.1 _ l _ a
  have ld := o.1 _ bd _ l
  have ad := o.1 _ bd _ la
  obtain ⟨H₀,q⟩ := y.restrict o ad
  have p₀ := y.agree q o (below_top ad) (at_top _ _)
  have ay : V.mem (V.app W η) (protectedRank V W ℓ) :=
    (V.adjoin_iff _ _ _).mpr (.inl ((y.2 _ (below_top ld) _).mpr ⟨_,a,fun _ z => z⟩))
  have re := p.initial.base (protectedRank.trans y o ld) ay
  have v₀ := s₃.inSegment b y o bd a l nw d e₁ m
  have r₀ : ∀ z ∈ c₁'.values w, carried V Y e f u z := fun _ z => r _ (g _ z) (v₀ _ z)
  have bv : c₁'.B ∈ c₁'.values w := by simp [returnData.values,lowData]
  have ba := g _ bv
  have bt : V.mem c₁'.B (V.app L n₂) := by rw [s₂.2.image]; exact (s₂.1.arrow.1.2 _ ax).1
  have bs := s₃.memberAt b y o bd a l nw₂ d e₁ bv bt
  obtain ⟨low,⟨T₁,i₁,W₁,p₁,z₁,z₂,sm,rest⟩⟩ := start
  have ed : (c₁'.lower f u).edge (V.app L V.empty) (V.app W η) k (lowered V f u w) T₁ i₁ W₁ p₁ :=
    ⟨z₁,z₂⟩
  have cp := s₃.collapsed.copy
  have bp := (s₃.touch nw ba).mpr (v₀ _ bv)
  have ch := p.initial.fold.chart
  have s₀ := returnData.roster s₂ d ed low re r₀ t q p₀ h v x pick cp.placed.hull
    (cp.nodes _ nw₂) (cp.placed.nodes nw₂) ra r ba ax ch.inside.1 ch.arrow.1 (ch.source _ bp) closed
  exact ⟨_,_,_,_,ed,sm,rest,s₃.rosterAt nw₂ pair ar h v x z₁.arrow z₁.target b ba bs s₀⟩

end IU13B2.Dyadic.InternalTree.Loom

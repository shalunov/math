import B2WideSegment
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



structure pinnedCompression (V : ZFCModel.{0}) (L f Q D i n W ℓ β j Y u e : V.obj) : Prop where
  initial : initialCompression V Q D i n (protectedRank V W ℓ) β j Y u e
  start : stageLevel V (V.app (V.app f L) V.empty) (V.app f ℓ) (V.app f (V.app W ℓ))
  later : stageLevel V (V.app (V.app f L) n) (V.app f ℓ) (V.app f (V.app W ℓ))
  near : V.mem (V.app f (V.app W ℓ)) (V.app Q V.empty)
  far : V.mem (V.app f (V.app W ℓ)) (V.app Q n)
  critical : V.mem (V.app f ℓ) (V.app Q V.empty) ∧ V.mem (V.app f ℓ) (V.app Q n) ∧
    V.app u (V.app f ℓ) = ℓ ∧ V.app i (V.app f ℓ) = ℓ
  agrees : ∀ x, V.mem x (V.app f (V.app W ℓ)) → V.app u x = V.app i x

variable (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)

include s₃ in
theorem stagePreparation.keep (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (ob : Inaccessible V β)
    (nw : V.mem n V.omega) (w : V.mem V.omega μ)
    (z : belowCriticalClosed V μ (V.app L n))
    (y : levels V δ W) (o : V.Ordinal δ) (b : V.mem β δ) (l : V.mem ℓ β)
    (s' : V.sub (V.app W ℓ) (V.app L V.empty)) (r : V.sub (V.app W ℓ) (V.app L n))
    (t : V.mem ℓ A) (u : V.mem (V.app W ℓ) A) :
    ∃ j Y p e, pinnedCompression V L f Q D i n W ℓ β j Y p e := by
  have c := s₃.collapsed
  have v₀ := V.laws.infinity.1.1
  have l₀ := o.1 _ b _ l
  have p := c.original.1.2.1 _ nw
  have q := c.original.1.2.1 _ v₀
  have m := c.above ob.1.1 nw _ l
  have m₀ := c.above ob.1.1 v₀ _ l
  obtain ⟨_,near,start⟩ := s₃.exactAt h v x v₀ y o l₀ m₀ s' t u
  obtain ⟨_,far,later⟩ := s₃.exactAt h v x nw y o l₀ m r t u
  have cover := protectedRank.cover (s₃.full.2 _ nw).2.1 p.2 m r y o l₀
    (c.copy.placed.tree.diagram.ranks _ nw) p.1
  obtain ⟨j,Y,g,e,k⟩ := s₃.descend h v x ob nw w z _ (protectedRank.size y o b ob l)
    cover (protectedRank.trans y o l₀)
  have ld := (s₃.full.2 _ v₀).2.1.ordinalSub q.2 (c.copy.placed.tree.diagram.ranks _ v₀) q.1 _ m₀
  obtain ⟨a,d⟩ := s₃.startAt t ld
  obtain ⟨a',d'⟩ := k.agreement _ a (by rw [d]; exact (V.adjoin_iff _ _ _).mpr (.inr rfl))
  refine ⟨j,Y,g,e,k,start,later,near,far,⟨a,a',d'.trans d,d⟩,?_⟩
  intro x₁ x₂
  have hc := c.copy.placed.hull.c
  obtain ⟨x₃,x₄,rfl⟩ := hc.maps.2 _ (hc.transitive _ (hc.maps.1.2 _ u).1 _ x₂)
  have m₁ := (hc.reflects x₄ u).mp x₂
  have m₂ := s₃.root.source _ near _ x₂
  have m₃ := (s₃.startAt x₄ ((s₃.touch v₀ x₄).mp m₂)).2
  exact (k.agreement _ m₂ (by rw [m₃]; exact (V.adjoin_iff _ _ _).mpr (.inl m₁))).2

end IU13B2.Dyadic.InternalTree.Loom

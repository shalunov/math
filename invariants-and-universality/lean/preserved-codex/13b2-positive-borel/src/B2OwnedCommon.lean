import B2OwnedTrace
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


variable {S₀ : returnData V}

/-- Both tables with all their relative domain points. -/
structure ownedBridge (V : ZFCModel.{0}) (X A k w : V.obj) (S : returnData V) : Prop where
  core : issuedRestriction V A S.B S.f k w S.I S.K
  arrow : Elementary V A S.B S.f
  powers : V.Product S.K S.K S.Z
  squares : V.Product S.I S.I S.P
  tuples : ∀ z, V.mem z S.K ↔ ∃ n, V.mem n V.omega ∧ V.Map z n k
  unary : ownedTable V X A S.f S.K S.I S.E
  binary : ownedTable V X A S.f S.Z S.P S.F
  short : subtreeQuotient V A S.B S.f S.I S.K S.E S.F S.L S.q
  fixed : ∀ x, V.mem x k → V.app S.f x = x

theorem ownedIssuer.common
    (a : ownedIssuer V T Q A k w S₀)
    (p : upperPath V D T i δ W) (p' : upperPath V D X j δ W)
    (sub : V.sub Q T) (ed : V.mem η δ) (ke : V.mem k η) (ow : V.Ordinal w)
    (t : widthGuard V T V.omega η) (x : widthGuard V X V.omega η)
    (v : stageLevel V T η A) (u : stageLevel V X η A) (m : V.mem A X) :
    ownedBridge V X A k w S₀ := by
  obtain ⟨_,_,_,_,⟨c,f⟩,_,_,r,s⟩ := a.seed
  have l := p.domains _ ed t _ (sub _ a.inner) v
  have l' := p'.domains _ ed x _ m u
  have z := l _ a.stock _ (sub _ c.owns.binary.input) (.inr (earlierProduct.iff.mpr c.owns.src))
  have low {P} (d : V.mem P A) : ∀ y, V.mem y Q → V.sub y P → V.mem y A :=
    fun _ b h => l _ d _ (sub _ b) (.inl h)
  have src {P} (d : V.mem P A) : ∀ y, V.mem y X → V.sub y P → V.mem y A :=
    fun _ b h => l' _ d _ b (.inl h)
  have u₁ := c.owns.unary.refocus r a.stock (src a.stock) (low a.stock)
    (p'.target _ m) (c.trans _ a.inner) c.arrow.1 f.arrow.1 f.restriction
  have u₂ := c.owns.binary.refocus s z (src z) (low z)
    (p'.target _ m) (c.trans _ a.inner) c.arrow.1 f.arrow.1 f.restriction
  have o := ord_mem p.root.large.1.1 ed
  have d : V.mem δ T := p.fixed ▸ (p.arrow.1.2 _ p.height).1
  have km := v.ordinalSub o p.target (p.target _ d _ ed) _ ke
  have y := (f.arrow.1.2 _ km).1
  have wt : V.mem w S₀.B := by
    rcases ord_trichotomy_native ow (f.arrow.map_ordinal f.target km (ord_mem o ke)) with eq|lt|gt
    · rwa [eq]
    · exact f.target _ y _ lt
    exact (IU16410.not_self V _ (f.jump _ gt)).elim
  refine ⟨⟨f.source,f.target,f.arrow.1,c.owns.labels,?_,km,a.stock,a.cover,f.jump,wt,f.span⟩,
    f.arrow,c.owns.src,c.owns.dst,c.owns.tuples,u₁,u₂,f.classes,f.fixes⟩
  intro z b _ h
  obtain ⟨_,_,j⟩ := (c.owns.tuples _).mp b
  obtain ⟨_,_,e⟩ := j.1 _ h
  exact ⟨_,_,e⟩

end IU13B2.Dyadic.InternalTree.Loom

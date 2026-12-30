import B2ChartContainment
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


theorem chartTree.ranges (d : chartTree V L I J U F)
    (base : chartRanges V (V.app L V.empty)) (u : ∃ x, V.mem x (V.app L V.empty))
    (kw : V.mem k V.omega) : chartRanges V (V.app L k) := by
  have z := V.laws.infinity.1.1
  obtain ⟨j,h⟩ := d.orig.arrow _ _ z kw (d.root k kw)
  exact base.down (d.orig.admissible _ _ _ z kw (d.root k kw) h) u.choose_spec

theorem chartRoster.inside (r : chartRoster V L I J f E π R W)
    (c : chartCopy V L I J U F P A T f π R) (e : chartEnum V (V.app f L) T E)
    (kw : V.mem k V.omega) (base : chartRanges V (V.app L V.empty))
    (u : ∃ x, V.mem x (V.app L V.empty))
    (a : issuedEdge V (V.app L k) Y i) (cl : seedClosed V a.κ (V.app L k)) :
    V.mem V.omega (V.app L k) ∧ chartSmall V (V.app L k) ∧
      V.mem T (V.app L k) ∧ V.mem (V.app W k) (V.app L k) := by
  have d := c.placed.tree
  have y := a.issuer
  have t := d.orig.ranks _ kw
  obtain ⟨w,h⟩ := chartSmall.fromSeed (d.ranges base u kw) t cl (ord_mem y.h.1.1 y.kδ) y.ωκ
  have s := c.placed.hull.c
  obtain ⟨sub,p⟩ := h.contains s.transitive s.count
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,x,_,o,_⟩ := r.2 _ kw
  rw [← map_at d.levels x] at o
  exact ⟨w,h,p,h.attempt t w s.count sub e o⟩

/-- Any later endpoint on this tree is allowed. The short move giving
    countable closure at k need not itself be the composite k → ℓ. -/
theorem chartRoster.issuedShift (r : chartRoster V L I J f E π R W)
    (c : chartCopy V L I J U F P A T f π R) (e : chartEnum V (V.app f L) T E)
    (base : chartRanges V (V.app L V.empty)) (u : ∃ x, V.mem x (V.app L V.empty))
    (kw : V.mem k V.omega) (lw : V.mem ℓ V.omega)
    (kl : V.atPair I k ℓ) (j₁ : StageArrow V J k ℓ j)
    (a : issuedEdge V (V.app L k) Y i) (cl : seedClosed V a.κ (V.app L k)) :
    ActualAttemptExtends V (V.app W ℓ) (V.app j (V.app W k)) := by
  obtain ⟨w,h,t,s⟩ := r.inside c e kw base u a cl
  obtain ⟨ρ,m,v⟩ := c.enumerateCollapse
  have z := c.placed.tree.orig.ranks _ kw
  exact r.shift c e kw lw kl j₁ w t
    (h.map (V.refl_bound _) (z _ w) m (z _ t)) m v s


end IU13B2.Dyadic.InternalTree.Loom

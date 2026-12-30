import B2SubtreeTables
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


/-- The two power set domains in this record are relative to the
    *same* model which owns the tables and uses the critical point. -/
structure subtreeOwner (V : ZFCModel.{0}) (A κ ℓ I K Z P F E : V.obj) : Prop where
  crit : V.mem κ A
  width : V.mem ℓ A
  less : V.mem κ ℓ
  labels : ∀ s, V.mem s I ↔ DistinctFiniteSeed V ℓ s
  tuples : ∀ s, V.mem s K ↔ ∃ n, V.mem n V.omega ∧ V.Map s n κ
  src : V.Product K K Z
  dst : V.Product I I P
  unary : subtreeTable V A K I F
  binary : subtreeTable V A Z P E

structure subtreeLow (a : localMove V δ W H κ ℓ θ R Y j A) : Prop where
  crit : V.mem κ A
  width : V.mem ℓ A
  labels : V.mem a.I A
  tuples : V.mem a.K A
  src : V.mem a.Z A
  dst : V.mem a.V₀ A
  unary : V.mem a.E₁ A
  binary : V.mem a.E₂ A

theorem localMove.subtreeLow (a : localMove V δ W H κ ℓ θ R Y j A)
    (h : Inaccessible V η) (v : levels V η W') (e : A = V.app W' η) (l : V.mem ℓ η) :
    subtreeLow a := by
  have k := h.1.1.1 _ l _ a.issuer.kell
  obtain ⟨t,i,m,b⟩ := a.lowTables v h l
  have z := column_product h v t t a.edge.sourcePairs
  have p := column_product h v i i a.edge.targetPairs
  have q := v.ordinals h.1.1 (at_top _ _)
  subst A
  exact ⟨q _ k,q _ l,i,t,z,p,m,b⟩

theorem subtreeLow.transfer (u : subtreeLow a₁)
    (e : Elementary V A B i) (b : V.isTrans B) (v : levels V η W') (h : Inaccessible V η)
    (p : A = V.app W' η) :
    subtreeOwner V B (V.app i κ) (V.app i ℓ) (V.app i a₁.I) (V.app i a₁.K)
      (V.app i a₁.Z) (V.app i a₁.V₀) (V.app i a₁.E₁) (V.app i a₁.E₂) := by
  subst A
  have w := rank_omega_mem h v
  have t := a₁.before
  have f := ((chartBase.rank h v).lists t b e).internalFinite
  have y := a₁.edge
  have l := subtreeTuples.move (flag:=true) e t b w u.width u.labels f
    (fun s => (y.labels _).trans subtreeTuples.distinct.symm)
  have k := subtreeTuples.move (flag:=false) e t b w u.crit u.tuples f
    (fun s => (y.tuples _).trans subtreeTuples.plain.symm)
  exact ⟨(e.1.2 _ u.crit).1,(e.1.2 _ u.width).1,(e.mem_iff u.crit u.width).mpr a₁.issuer.kell,
    fun _ => (l _).trans subtreeTuples.distinct,fun _ => (k _).trans subtreeTuples.plain,
    subtreeProduct e t b u.tuples u.src y.sourcePairs,subtreeProduct e t b u.labels u.dst y.targetPairs,
    subtreeTable.image e t b u.tuples u.labels (rank_power_mem h v u.tuples)
      (rank_power_mem h v u.labels) u.unary y.table,
    subtreeTable.image e t b u.src u.dst (rank_power_mem h v u.src)
      (rank_power_mem h v u.dst) u.binary y.table₂⟩

end IU13B2.Dyadic.InternalTree.Loom

import B2FixedTreeCoordinate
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

theorem localMove.images (a : localMove V δ W H κ ℓ θ R Y j A)
    (ka : V.mem a.K A) : V.sub a.I (V.app j a.K) ∧ fixedPure V (V.app j a.K) := by
  have h := a.issuer
  have sub := issuer_below h
  have x := h.r.trans h.θo (at_top _ _)
  have k := x _ (sub _ h.ax) _ ka
  have p : fixedPure V a.K := by
    intro g m t w
    obtain ⟨_,_,r⟩ := (a.edge.tuples _).mp m
    obtain ⟨i,_,rfl⟩ := r.1 _ w
    exact ⟨_,_,rfl⟩
  refine ⟨?_,p.move h.el x h.ty k⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,o,_⟩ := actual_aligned_chosen h a.before a.after a.step.1 a.edge
  have c := o.seeds.coordinates
  intro s i
  have d := (c.domains.2 _ i).1
  have l := (h.el.sub_iff x h.ty (sub _ d) k).mpr (by
    intro y v
    exact (a.edge.tuples _).mpr ⟨_,(c.lengths.2 _ i).1,(c.stock _ i y).mp v⟩)
  exact l _ (o.sections _ i).1

theorem localMove.combine (a : localMove V δ W H κ ℓ θ R Y j A)
    (b : chartLists V A) (u : V.mem i a.I) (v : V.mem k a.I) :
    ∃ t r s, V.mem t a.I ∧ V.mem r A ∧ V.mem s A ∧
      fixedProjection V (V.app j r) t i ∧ fixedProjection V (V.app j s) t k := by
  have h := a.issuer
  have tx := h.r.trans h.θo (at_top _ _)
  have inside := tx _ (issuer_below h _ h.ax)
  obtain ⟨O,_,_,_,_,_,_,_,_,_,_,o,_⟩ := actual_aligned_chosen h a.before a.after a.step.1 a.edge
  have c := o.seeds.coordinates
  obtain ⟨t,w,r,s⟩ := c.order.directed _ _ u v
  have read x (l : V.mem x a.I) (g : V.atPair O x t) :
      ∃ r, V.mem r A ∧ fixedProjection V (V.app j r) t x := by
    obtain ⟨f,m,p,_⟩ := c.read _ _ l w g
    have n := (c.lengths.2 _ l).1
    have sub := V.omega_ord.1 _ (c.lengths.2 _ w).1
    have q := fixedMapUp sub m
    have y := b.tuple n (fixedMapUp (b.trans _ b.omega) q)
    refine ⟨f,y,?_⟩
    rw [chartPathPush h.el tx h.ty (inside _ b.omega) (inside _ y) n q]
    exact fixedProjection.ofPosition p m (c.labels _ l) (c.labels _ w)
  obtain ⟨r',m,p⟩ := read _ u r
  obtain ⟨s',l,g⟩ := read _ v s
  exact ⟨t,r',s',w,m,l,p,g⟩

end IU13B2.Dyadic.InternalTree.Loom

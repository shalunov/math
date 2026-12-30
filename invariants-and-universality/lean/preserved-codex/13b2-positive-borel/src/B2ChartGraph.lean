import B2ChartElementary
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


theorem chartHull.fromPair (h : chartHull V P A T f)
    (w : V.mem J A) (p : V.atPair (V.app f J) i j) :
    ∃ x y, V.mem x A ∧ V.mem y A ∧ V.app f x = i ∧ V.app f y = j ∧ V.atPair J x y := by
  obtain ⟨a,b⟩ := sharp_ambient_ordered_mem_fields h.c.transitive
    (h.c.transitive _ (h.c.maps.1.2 _ w).1 _ p)
  obtain ⟨x,d,rfl⟩ := h.c.maps.2 _ a
  obtain ⟨y,e,rfl⟩ := h.c.maps.2 _ b
  exact ⟨x,y,d,e,rfl,rfl,(h.c.graph_entry w d e).mp p⟩

theorem chartHull.map (h : chartHull V P A T f)
    (xa : V.mem X A) (ya : V.mem Y A) (ja : V.mem j A)
    (m : V.Map j X Y) : V.Map (V.app f j) (V.app f X) (V.app f Y) := by
  apply LevyGraph.map
  constructor
  · intro z q
    obtain ⟨s,d,r,rfl⟩ := h.back ja q
    obtain ⟨x,l,rfl⟩ := m.1 _ r
    obtain ⟨u,v⟩ := h.c.unpack d
    exact ⟨_,_,(h.c.reflects u xa).mpr l,(h.c.reflects v ya).mpr (m.2 _ l).1,h.c.ordered d⟩
  intro i x
  obtain ⟨a,d,r,rfl⟩ := h.back xa x
  have w := h.entry m ja d r
  refine ⟨_,(h.c.reflects w ya).mpr (m.2 _ r).1,
    (h.c.graph_entry ja d w).mpr (m.2 _ r).2,?_⟩
  intro k e
  obtain ⟨x,y,x₁,_,eq,rfl,b⟩ := h.fromPair ja e
  have t := h.c.injective _ _ x₁ d eq
  subst x
  exact congrArg _ (map_at m b).symm

theorem chartHull.eval (h : chartHull V P A T f)
    (xa : V.mem X A) (ya : V.mem Y A) (ja : V.mem j A)
    (m : V.Map j X Y) (u : V.mem x A) (v : V.mem x X) :
    V.app (V.app f j) (V.app f x) = V.app f (V.app j x) :=
  map_at (h.map xa ya ja m) ((h.c.graph_entry ja u (h.entry m ja u v)).mpr (m.2 _ v).2)

theorem chartHull.trans (h : chartHull V P A T f)
    (xa : V.mem X A) (t : V.isTrans X) : V.isTrans (V.app f X) := by
  intro x z y w
  obtain ⟨a,d,r,rfl⟩ := h.back xa z
  obtain ⟨b,e,u,rfl⟩ := h.back d w
  exact (h.c.reflects e xa).mpr (t _ r _ u)

theorem chartHull.count (h : chartHull V P A T f)
    (xa : V.mem X A) : Count V (V.app f X) := by
  obtain ⟨j,m,s⟩ := h.c.count
  have u : V.sub (V.app f X) T := h.c.transitive _ (h.c.maps.1.2 _ xa).1
  obtain ⟨k,l,r⟩ := chartRestrict m u (fun _ t => t)
  refine ⟨k,l,?_⟩
  intro a b z w e
  exact s _ _ (u _ z) (u _ w) ((r _ z).symm.trans (e.trans (r _ w)))


end IU13B2.Dyadic.InternalTree.Loom

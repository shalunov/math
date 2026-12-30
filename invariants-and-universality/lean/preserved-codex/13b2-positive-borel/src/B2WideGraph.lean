import B2WideOrdered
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


theorem wideChart.fromPair (h : wideChart V P A T f κ)
    (w : V.mem J A) (p : V.atPair (V.app f J) i j) :
    ∃ x y, V.mem x A ∧ V.mem y A ∧ V.app f x = i ∧ V.app f y = j ∧ V.atPair J x y := by
  obtain ⟨a,b⟩ := sharp_ambient_ordered_mem_fields h.c.transitive
    (h.c.transitive _ (h.c.maps.1.2 _ w).1 _ p)
  obtain ⟨x,d,rfl⟩ := h.c.maps.2 _ a
  obtain ⟨y,e,rfl⟩ := h.c.maps.2 _ b
  exact ⟨x,y,d,e,rfl,rfl,(h.c.graph_entry w d e).mp p⟩

theorem wideChart.map (h : wideChart V P A T f κ)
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

theorem wideChart.eval (h : wideChart V P A T f κ)
    (xa : V.mem X A) (ya : V.mem Y A) (ja : V.mem j A)
    (m : V.Map j X Y) (u : V.mem x A) (v : V.mem x X) :
    V.app (V.app f j) (V.app f x) = V.app f (V.app j x) :=
  map_at (h.map xa ya ja m) ((h.c.graph_entry ja u (h.entry m ja u v)).mpr (m.2 _ v).2)


theorem wideChart.imageCount (h : wideChart V P A T f κ) (xa : V.mem X A)
    (ja : V.mem j A) (w : V.mem j X)
    (m : V.mem i A) (t : V.mem i X) (p : V.Map i j V.omega) (q : V.InjOn i j) :
    stageCount V (V.app f X) (V.app f j) := by
  have a := h.c.hull.nat
  have eq : V.app f V.omega = V.omega := by
    apply V.laws.ext
    intro x
    rw [h.c.graph.image a]
    constructor
    · rintro ⟨y,_,s',rfl⟩
      rwa [h.c.fixed V.omega_ord.1 h.nats _ s']
    intro s'
    exact ⟨_,h.nats _ s',s',h.c.fixed V.omega_ord.1 h.nats _ s'⟩
  refine ⟨(h.c.reflects ja xa).mpr w,_,(h.c.reflects m xa).mpr t,eq ▸ h.map ja a m p,?_⟩
  intro x y x' y' e
  obtain ⟨u,d,b,rfl⟩ := h.back ja x'
  obtain ⟨v,l,c,rfl⟩ := h.back ja y'
  rw [h.eval ja a m p d b,h.eval ja a m p l c] at e
  exact congrArg _ (q _ _ b c (h.c.injective _ _ (h.entry p m d b) (h.entry p m l c) e))


end IU13B2.Dyadic.InternalTree.Loom

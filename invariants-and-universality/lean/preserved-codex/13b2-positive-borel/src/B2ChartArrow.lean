import B2ChartSquare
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


theorem chartHull.naturals (h : chartHull V P A T f)
    (la : V.mem L A) (ua : V.mem U A) (l : V.Map L V.omega U) :
    V.Map (V.app f L) V.omega (V.app f U) ∧
    ∀ i, V.mem i V.omega → V.app (V.app f L) i = V.app f (V.app L i) := by
  have m := h.map h.c.hull.nat ua la l
  rw [h.c.omega] at m
  refine ⟨m,?_⟩
  intro i u
  have e := h.eval h.c.hull.nat ua la l (h.nats _ u) u
  rw [h.c.digit u] at e
  exact e

theorem chartHull.order (h : chartHull V P A T f) (ia : V.mem I A)
    (i₁ : V.mem i V.omega) (k₁ : V.mem k V.omega) :
    V.atPair (V.app f I) i k ↔ V.atPair I i k := by
  have r := h.c.graph_entry ia (h.nats _ i₁) (h.nats _ k₁)
  rwa [h.c.digit i₁,h.c.digit k₁] at r

theorem chartHull.arrow (h : chartHull V P A T f) (ja : V.mem J A)
    (i₁ : V.mem i V.omega) (k₁ : V.mem k V.omega) (ga : V.mem j A) :
    StageArrow V (V.app f J) i k (V.app f j) ↔ StageArrow V J i k j := by
  have x := h.c.hull.pairs _ _ (h.nats _ i₁) (h.nats _ k₁)
  have b := h.c.graph_entry ja x ga
  rw [h.c.ordered x,h.c.digit i₁,h.c.digit k₁] at b
  simpa only [StageArrow,exists_eq_left] using b

theorem chartHull.backArrow (h : chartHull V P A T f) (ja : V.mem J A)
    (t : StageArrow V (V.app f J) i k j) :
    ∃ x y g, V.mem x A ∧ V.mem y A ∧ V.mem g A ∧ V.app f x = i ∧ V.app f y = k ∧
      V.app f g = j ∧ StageArrow V J x y g := by
  obtain ⟨_,rfl,z⟩ := t
  obtain ⟨w,g,u,v,e,rfl,b⟩ := h.fromPair ja z
  have m := (h.c.maps.1.2 _ u).1
  rw [e] at m
  obtain ⟨it,kt⟩ := sharp_ambient_ordered_mem_fields h.c.transitive m
  obtain ⟨x,r,rfl⟩ := h.c.maps.2 _ it
  obtain ⟨y,s,rfl⟩ := h.c.maps.2 _ kt
  have p := h.c.hull.pairs _ _ r s
  exact ⟨x,y,g,r,s,v,rfl,rfl,rfl,w,h.c.injective _ _ u p
    (e.trans (h.c.ordered p).symm),b⟩

theorem chartHull.arrowAt (h : chartHull V P A T f) (ja : V.mem J A)
    (i₁ : V.mem i V.omega) (k₁ : V.mem k V.omega)
    (t : StageArrow V (V.app f J) i k j) :
    ∃ g, V.mem g A ∧ V.app f g = j ∧ StageArrow V J i k g := by
  obtain ⟨x,y,g,u,v,b,r,s,e,q⟩ := h.backArrow ja t
  have l := h.c.injective _ _ u (h.nats _ i₁) (r.trans (h.c.digit i₁).symm)
  have m := h.c.injective _ _ v (h.nats _ k₁) (s.trans (h.c.digit k₁).symm)
  exact ⟨g,b,e,l ▸ m ▸ q⟩


end IU13B2.Dyadic.InternalTree.Loom

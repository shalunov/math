import B2ChartArrow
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


/-- The entire elementary diagram survives the actual collapse, with
    exactly the original order on internal naturals and all composites. -/
theorem chartHull.diagram (h : chartHull V P A T f)
    (la : V.mem L A) (ua : V.mem U A) (ia : V.mem I A) (ja : V.mem J A) (fa : V.mem F A)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (l : V.Map L V.omega U) (o : OriginalTreeDiagram V L I J F) :
    OriginalTreeDiagram V (V.app f L) (V.app f I) (V.app f J) (V.app f F) := by
  have t i (m : V.mem i V.omega) := h.entry l la (h.nats _ m) m
  have z := (h.naturals la ua l).2
  have rel i k (u : V.mem i V.omega) (v : V.mem k V.omega)
      (p : TreeStep V (V.app f I) i k) : TreeStep V I i k := p.imp_right (h.order ia u v).mp
  constructor
  · intro i u
    rw [z _ u]
    exact h.trans (t _ u) (o.ranks _ u)
  · intro i k u v p
    obtain ⟨g,_,rfl,e⟩ := o.arrow i k u v (rel i k u v p)
    obtain ⟨d,b,q⟩ := h.rules.2.1 _ _ ja
      (h.c.hull.pairs _ _ (h.nats _ u) (h.nats _ v)) ⟨_,e⟩
    exact ⟨_,(h.arrow ja u v b).mpr ⟨_,rfl,q⟩⟩
  · intro i k g u v p a
    obtain ⟨d,b,rfl,q⟩ := h.arrowAt ja u v a
    obtain ⟨π,y⟩ := h.make (t _ u)
    obtain ⟨σ,w⟩ := h.make (t _ v)
    rw [z _ u,z _ v]
    exact y.down w h (t _ u) (t _ v) b (o.admissible _ _ _ u v (rel i k u v p) q)
  · intro i k g d a b
    obtain ⟨x,y,j,m,n,_,rfl,rfl,rfl,e⟩ := h.backArrow ja a
    obtain ⟨x',y',j',r,s,_,p,q,rfl,e'⟩ := h.backArrow ja b
    have l₁ := h.c.injective _ _ r m p
    have l₂ := h.c.injective _ _ s n q
    exact congrArg _ (o.unique _ _ _ _ e (l₁ ▸ l₂ ▸ e'))
  · intro i k n b d r u v w ik kn c₁ c₂ c₃ x m
    obtain ⟨g,a₁,rfl,e₁⟩ := h.arrowAt ja u v c₁
    obtain ⟨k',a₂,rfl,e₂⟩ := h.arrowAt ja v w c₂
    obtain ⟨r',a₃,rfl,e₃⟩ := h.arrowAt ja u w c₃
    have i₁ := rel _ _ u v ik
    have i₂ := rel _ _ v w kn
    have y := (o.admissible _ _ _ u v i₁ e₁).1
    have y' := (o.admissible _ _ _ v w i₂ e₂).1
    rw [z _ u] at m
    obtain ⟨a,b,p,rfl⟩ := h.back (t _ u) m
    have c := o.cocycle _ _ _ _ _ _ u v w i₁ i₂ e₁ e₂ e₃ a p
    have d := h.entry y a₁ b p
    have ikn : TreeStep V I i n := by
      rcases i₁ with rfl|i₁
      · exact i₂
      rcases i₂ with rfl|i₂
      · exact .inr i₁
      exact .inr (tr _ _ _ i₁ i₂)
    have r₁ := (o.admissible _ _ _ u w ikn e₃).1
    rw [h.eval (t _ u) (t _ v) a₁ y b p,
      h.eval (t _ v) (t _ w) a₂ y' d (y.2 _ p).1,h.eval (t _ u) (t _ w) a₃ r₁ b p,c]
  intro i k g e
  obtain ⟨_,_,j,_,_,b,_,_,rfl,q⟩ := h.backArrow ja e
  exact (h.c.reflects b fa).mpr (o.bound _ _ _ q)


end IU13B2.Dyadic.InternalTree.Loom

import B2IntervalStock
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

/-- Old graph data for a scheduled arrow. No receiving copy position,
    factor, no-ranking claim, or branch is part of these conditions. -/
structure scheduledIssuer (ι : Inclusion V N₀) (L I J B D i j f r : V.obj) (π Q : N₀.obj)
    (a : issuedEdge V (V.app L i) (V.app L j) f) : Prop where
  keep : V.mem j B
  forward : V.atPair I i j
  arrow : StageArrow V J i j f
  source : V.sub a.κ (V.app L i)
  length : V.sub (V.app D j) a.ℓ
  target : ι.j (V.app a.j (V.app L i)) = Q
  initial : StageArrow V J V.empty i r
  base : ∀ x, V.mem x (V.app L V.empty) → N₀.atPair π (ι.j x) (ι.j (V.app a.j (V.app r x)))
  earlier : ∀ v, V.mem v B → v ≠ V.empty → TreeStep V I v i →
    ∃ u ρ g, ∃ b : issuedEdge V (V.app L u) (V.app L v) ρ,
      earlierEdge V L I J B i v u ρ g a.κ b ∧ V.sub b.ℓ (V.app D i)

theorem scheduledIssuer.next {a : issuedEdge V (V.app L i) (V.app L j) f}
    (h : scheduledIssuer ι L I J B D i j f r π₀ Q₀ a)
    (orig : OriginalTreeDiagram V L I J F)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (lm : V.Map L V.omega U) (fw : ∀ i j, V.atPair I i j → V.mem i j)
    (sub : V.sub B V.omega) (root : N₀.Map π₀ (ι.j (V.app L V.empty)) Q₀)
    (ib : V.mem i B)
    (pos : CopyPosition N₀ (ι.j L) (ι.j I) (ι.j J) π₀ Q₀ (ι.j i) s₀)
    (v : seesInterval ι (V.app L i) (V.app D i) s₀) :
    NominalOldStep ι (V.app L i) (V.app L j) f Q₀ s₀ ∧
    ∃ b, Elementary N₀ (ι.j (V.app L j)) Q₀ b ∧ seesInterval ι (V.app L j) (V.app D j) b ∧
      ∀ x, N₀.mem x (ι.j (V.app L i)) → N₀.app b (N₀.app (ι.j f) x) = N₀.app s₀ x := by
  have w := a.coveredComparison orig tr lm fw sub root ib h.keep h.forward h.arrow pos h.target
    h.initial h.base (by
      intro y q g m
      obtain ⟨u,ρ,t,b',z,l⟩ := h.earlier y q g m
      exact ⟨u,ρ,t,b',z,fun _ e => v _ (l _ e)⟩)
  have iw := sub _ ib
  have jw := sub _ h.keep
  have fm := (orig.admissible _ _ _ iw jw (.inr h.forward) h.arrow).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,o,d⟩ := actual_aligned_chosen a.issuer
    (orig.ranks _ iw) (orig.ranks _ jw) fm a.edge
  obtain ⟨b,e,cover,sq⟩ := issuer_ordinals a.issuer o d h.source
  have b₁ := actual_inclusion_elementary ι e
  rw [h.target] at b₁
  refine ⟨w.2,ι.j b,b₁,?_,?_⟩
  · intro x t
    obtain ⟨u,g,y⟩ := cover _ (h.length _ t)
    exact ⟨_,(ι.mem _ _).mpr g,by rw [lift_app ι e.1 g,y]⟩
  intro x t
  have sm := pos.2.2.1.1
  rw [lift_app ι lm iw] at sm
  have eq := map_at (lift_map ι a.issuer.el.1) (w.1 _ (sm.2 _ t).2)
  obtain ⟨y,p,rfl⟩ := (ι.members _ _).mp t
  have ax := issuer_below a.issuer _ a.issuer.ax
  have xp := a.issuer.r.trans a.issuer.θo (at_top _ _) _ ax _ p
  rw [←eq,lift_app ι fm p,lift_app ι e.1 (fm.2 _ p).1,lift_app ι a.issuer.el.1 xp,sq _ p]

end IU13B2.Dyadic.InternalTree.Loom

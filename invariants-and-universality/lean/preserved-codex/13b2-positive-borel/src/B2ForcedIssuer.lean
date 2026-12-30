import B2FirstBookOpening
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

variable (orig : OriginalTreeDiagram V L I J F)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (lm : V.Map L V.omega U) (fw : ∀ i j, V.atPair I i j → V.mem i j)
    (sub : V.sub B V.omega) (root : N₀.Map π₀ (ι.j (V.app L V.empty)) Q₀)
    (ib : V.mem i B)
    (pos : CopyPosition N₀ (ι.j L) (ι.j I) (ι.j J) π₀ Q₀ (ι.j i) s₀)
    (cov : seesInterval ι (V.app L i) (V.app D i) s₀)

include orig tr lm fw sub root ib pos cov in
theorem scheduledIssuer.restricts {a : issuedEdge V (V.app L i) (V.app L j) f}
    (h : scheduledIssuer ι L I J B D i j f r π₀ Q₀ a) :
    ∀ x, V.mem x (V.app L i) → N₀.app s₀ (ι.j x) = ι.j (V.app a.j x) := by
  have q := a.coveredComparison orig tr lm fw sub root ib h.keep h.forward h.arrow pos h.target
    h.initial h.base (by
      intro y b n m
      obtain ⟨u,ρ,t,b',z,l⟩ := h.earlier y b n m
      exact ⟨u,ρ,t,b',z,fun _ e => cov _ (l _ e)⟩)
  have sm := pos.2.2.1.1
  rw [lift_app ι lm (sub _ ib)] at sm
  intro x v
  have z := map_at (lift_map ι a.issuer.el.1) (q.1 _ (sm.2 _ ((ι.mem _ _).mpr v)).2)
  have k := a.issuer.r.trans a.issuer.θo (at_top _ _) _ (issuer_below a.issuer _ a.issuer.ax) _ v
  exact z.symm.trans (lift_app ι a.issuer.el.1 k)

theorem issuedEdge.moves (a : issuedEdge V A T f) : V.mem a.κ (V.app a.j a.κ) := by
  have w := a.issuer
  have kx := issuer_below w _ (w.v.ordinals w.h.1.1 (at_top _ _) _ w.kδ)
  have jo := w.el.map_ordinal w.ty kx (ord_mem w.h.1.1 w.kδ)
  have p : V.mem a.ℓ (supportCutoff a.ℓ) := below_top (below_top (at_top _ _))
  exact jo.1 _ (jo.1 _ w.jump _ p) _ w.kell

include orig tr lm fw sub root ib pos cov in
theorem scheduledIssuer.criticalUnique {a : issuedEdge V (V.app L i) (V.app L j) f}
    {z : issuedEdge V (V.app L i) (V.app L k) q}
    (h : scheduledIssuer ι L I J B D i j f r π₀ Q₀ a)
    (y : scheduledIssuer ι L I J B D i k q w π₀ Q₀ z) : a.κ = z.κ := by
  have eq (x) (m : V.mem x (V.app L i)) := ι.inj _ _
    ((h.restricts orig tr lm fw sub root ib pos cov _ m).symm.trans
      (y.restricts orig tr lm fw sub root ib pos cov _ m))
  have oa := ord_mem a.issuer.h.1.1 a.issuer.kδ
  have oz := ord_mem z.issuer.h.1.1 z.issuer.kδ
  apply V.laws.ext
  intro x
  constructor
  · intro m
    refine (ord_compare oz oa).resolve_right ?_ x m
    intro l
    have k := z.moves
    rw [← eq _ (h.source _ l),a.issuer.fixed _ l] at k
    exact not_self k
  intro m
  refine (ord_compare oa oz).resolve_right ?_ x m
  intro l
  have k := a.moves
  rw [eq _ (y.source _ l),z.issuer.fixed _ l] at k
  exact not_self k


end IU13B2.Dyadic.InternalTree.Loom

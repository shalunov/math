import B2CopyOrdinals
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

/-- A retained ancestor comes with a single arrow to the current
    stage. The later arrows must have preserved its support interval. -/
def earlierEdge (V : ZFCModel.{0}) (L I J B i v u ρ g κ : V.obj)
    (b : issuedEdge V (V.app L u) (V.app L v) ρ) :=
  V.mem u B ∧ V.atPair I u v ∧ StageArrow V J u v ρ ∧ StageArrow V J v i g ∧
    seedClosed V b.κ (V.app L u) ∧ V.sub b.ℓ κ ∧ ∀ x, V.mem x b.ℓ → V.app g x = x

def seesInterval (ι : Inclusion V N₀) (A ℓ : V.obj) (s : N₀.obj) :=
  ∀ x, V.mem x ℓ → ∃ y, N₀.mem y (ι.j A) ∧ N₀.app s y = ι.j x

theorem seesInterval.fixed (v : seesInterval ι A ℓ s₀)
    (s : Elementary N₀ (ι.j A) Q₀ s₀) (t : V.isTrans A) (p : V.Ordinal ℓ) :
    ∀ x, V.mem x ℓ → N₀.app s₀ (ι.j x) = ι.j x := by
  have cover : ∀ x, N₀.mem x (ι.j ℓ) → ∃ y, N₀.mem y (ι.j A) ∧ N₀.app s₀ y = x := by
    intro x a
    obtain ⟨z,w,rfl⟩ := (ι.members _ _).mp a
    exact v _ w
  exact fun x a => (fixed_on_covered (Rise.trans_image ι t) s (Rise.trans_image ι p.1)
    cover _ ((ι.mem _ _).mpr a)).2

theorem issuedEdge.compareIntervals (a : issuedEdge V (V.app L i) (V.app L j) f)
    (orig : OriginalTreeDiagram V L I J F) (lm : V.Map L V.omega U)
    (sub : V.sub B V.omega) (ib : V.mem i B)
    (pos : CopyPosition N₀ (ι.j L) (ι.j I) (ι.j J) π₀ Q₀ (ι.j i) s₀)
    (h : ∀ v, V.mem v B → v ≠ V.empty → TreeStep V I v i →
      ∃ u ρ g, ∃ b : issuedEdge V (V.app L u) (V.app L v) ρ,
        earlierEdge V L I J B i v u ρ g a.κ b ∧ seesInterval ι (V.app L i) b.ℓ s₀) :
    ordinalTrace ι L I J B i s₀ (ι.j a.j) := by
  have iw := sub _ ib
  have c' := pos.2.2.1
  rw [lift_app ι lm iw] at c'
  intro v vb vn vi
  obtain ⟨u,ρ,g,b,⟨ub,uv,fg,gg,sc,sl,hg⟩,cov⟩ := h _ vb vn vi
  refine ⟨u,ρ,g,b,ub,uv,fg,gg,sc,?_⟩
  have o := ord_mem b.issuer.h.1.1 b.issuer.ellδ
  have inc := issuer_below a.issuer
  intro x l
  have k := sl _ l
  have q := a.issuer.v.ordinals a.issuer.h.1.1 (at_top _ _) _ (a.issuer.h.1.1.1 _ a.issuer.kδ _ k)
  rw [hg _ l,lift_app ι a.issuer.el.1 (inc _ q),a.issuer.fixed _ k,cov.fixed c' (orig.ranks _ iw) o _ l]

end IU13B2.Dyadic.InternalTree.Loom

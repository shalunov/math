import B2PostCompose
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
variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

/-- Evaluate a retained incoming support in the current stage. The
    whole carrier of a discarded stage is never compared. -/
def supportHistory (ι : Inclusion V N₀) (L I J B i : V.obj) (π c : N₀.obj)
    {T f : V.obj} (a : issuedEdge V (V.app L i) T f) (l : N₀.obj) :=
  (∀ g x, StageArrow V J V.empty i g → V.mem x (V.app L V.empty) →
    N₀.atPair π (ι.j x) (N₀.app l (ι.j (V.app a.j (V.app g x))))) ∧
  ∀ v, V.mem v B → v ≠ V.empty → TreeStep V I v i →
    ∃ u ρ, ∃ b : issuedEdge V (V.app L u) (V.app L v) ρ,
      V.mem u B ∧ V.atPair I u v ∧ StageArrow V J u v ρ ∧ seedClosed V b.κ (V.app L u) ∧
      ∀ k, Elementary V (V.app L v) (V.app b.j (V.app L u)) k →
        ∀ g t, StageArrow V J v i g → V.mem t (V.app L v) → V.mem (V.app k t) b.I →
          N₀.app c (ι.j (V.app g t)) = N₀.app l (ι.j (V.app a.j (V.app g t)))

theorem supportHistory.complete {a : issuedEdge V (V.app L i) T f}
    (h : supportHistory ι L I J B i π₀ s₀ a c₁)
    (orig : OriginalTreeDiagram V L I J F)
    (sub : V.sub B V.omega) (ib : V.mem i B)
    (r : TreeStep V I V.empty i)
    (e : ∀ x, V.mem x (V.app a.W a.δ) → N₀.app p₁ (ι.j x) = N₀.app c₁ (ι.j (V.app a.j x))) :
    NominalHistory ι L I J B i π₀ s₀ p₁ := by
  have inA := a.issuer.v.trans a.issuer.h.1.1 (at_top _ _) _ a.issuer.ax
  have iw := sub _ ib
  constructor
  · intro g x ff m
    have a' := (orig.admissible _ _ _ V.laws.infinity.1.1 iw r ff).1
    rw [e _ (inA _ (a'.2 _ m).1)]
    exact h.1 _ _ ff m
  intro v vb vn vi
  obtain ⟨u,ρ,b,ub,uv,f₀,w,g⟩ := h.2 v vb vn vi
  have vw := sub _ vb
  have uw := sub _ ub
  have z := (orig.admissible _ _ _ uw vw (.inr uv) f₀).1
  obtain ⟨D,k,l,q,_,y⟩ := b.basis (orig.ranks _ uw) (orig.ranks _ vw) z w
  refine ⟨u,ρ,D,ub,uv,f₀,y,?_⟩
  intro j t j₀ t₀ u₀
  rw [e _ (inA _ ((orig.admissible _ _ _ vw iw vi j₀).1.2 _ u₀).1)]
  exact g _ l _ _ j₀ u₀ ((q _).mp t₀).2


end IU13B2.Dyadic.InternalTree.Loom

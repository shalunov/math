import SignedLine1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (J E : GroupCode M) {Q R S A ρ σ τ θ d e f g h x y : M.obj}

theorem morph_inverse (p : Hom J E h) (hx : M.mem x J.carrier) :
    M.app h (J.inverse x) = E.inverse (M.app h x) := by
  have ix := inverse_mem J hx
  have v := (p.1.2 _ hx).1
  have i := (p.1.2 _ ix).1
  have r := p.2.2 _ _ ix hx
  rw [(show J.prod (J.inverse x) x = J.id from (J.inv_law _ hx).1),p.2.1] at r
  have w := congrArg (fun z => E.prod z (E.inverse (M.app h x))) r
  rw [assoc E i v (inverse_mem E v),
    (show E.prod (M.app h x) (E.inverse (M.app h x)) = E.id from (E.inv_law _ v).2),
    (show E.prod (M.app h (J.inverse x)) E.id = M.app h (J.inverse x) from (E.unit_law _ i).2),
    (show E.prod E.id (E.inverse (M.app h x)) = E.inverse (M.app h x) from
      (E.unit_law _ (inverse_mem E v)).1)] at w
  exact w.symm

theorem LinearCopy.distance (c : LinearCopy J E R ρ σ d e h)
    (hx : M.mem x J.carrier) (hy : M.mem y J.carrier) :
    M.app e (difference E (M.app h x) (M.app h y)) = M.app d (difference J x y) := by
  have v := c.length _ (delta_mem J hx hy)
  unfold difference at *
  rw [c.embedding.1.2.2 _ _ (inverse_mem J hx) hy,morph_inverse J E c.embedding.1 hx] at v
  exact v

theorem LinearCopy.signed (s : SignedLine M Q R S) (c : LinearCopy J E R ρ σ d e h)
    (v : SignedAction J Q R S ρ τ) (w : SignedAction E Q R S σ θ) (a : Action J R ρ) :
    LinearCopy J E S τ θ d e h := by
  refine ⟨c.embedding,?_,c.length⟩
  intro z x hz hx
  have k := (c.embedding.1.1.2 _ hx).1
  rcases (s _).mp hz with ⟨b,hb,rfl⟩|⟨b,hb,n,rfl⟩
  · rw [v.pos _ _ hb hx,w.pos _ _ hb k,c.scalar _ _ hb hx]
  · rw [v.neg _ _ hb n hx,w.neg _ _ hb n k,morph_inverse J E c.embedding.1 (a.mem J hb hx),
      c.scalar _ _ hb hx]

theorem SignedAction.absolute (s : SignedLine M Q R S) (u : Magnitude M S R A)
    (v : SignedAction E Q R S σ θ) (a : Action E R σ)
    (n : CutNorm E Q R f e) (l : Homogeneous E R g σ e) :
    ∀ z x, M.mem z S → M.mem x E.carrier →
      M.app e (joinVal M θ z x) = joinVal M g (M.app A z) (M.app e x) := by
  intro z x hz hx
  rcases (s _).mp hz with ⟨b,hb,rfl⟩|⟨b,hb,h,rfl⟩
  · rw [v.pos _ _ hb hx,u.2 _ _ _ hz rfl,l _ _ hb hx]
  · rw [v.neg _ _ hb h hx,n.symm _ (a.mem E hb hx),u.2 _ _ _ hz rfl,l _ _ hb hx]

end IU1796.History

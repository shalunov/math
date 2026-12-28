import IUA41Haar
import IUA41Displacement

noncomputable section
open InvariantsUniversality.JPCube (Cantor fairHaar boolXor)
attribute [local instance] boolXor
namespace IUA41


open MeasureTheory Filter Topology
open scoped Classical

namespace Shear

variable {ι D : Type} [Fintype ι] {p : ι → Operator} {t : Cantor}

/-- The six finite families. The last three are needed only to verify
the exchange identities on the Hilbert space. -/
structure Six (p : ι → Operator) (t : Cantor) (R : (Triple → Triple) → Prop) : Prop where
  ha : ∀ i, R ((A p t).move i)
  hb : ∀ i, R (B.move i)
  hc : ∀ i, R (C.move i)
  hab : ∀ i, R ((AB p).move i)
  hbc : ∀ i, R (BC.move i)
  hac : ∀ i, R ((AC p t).move i)

theorem six_haar (p : ι → Operator) (t : Cantor) :
    Six p t (fun f => MeasurePreserving f tripleHaar tripleHaar) where
  ha i := xy_haar ((Coeff.cont p i.1).add continuous_const)
  hb i := yz_haar (Oct.continuous_scale i)
  hc i := zx_haar (Oct.continuous_scale i)
  hab i := xz_haar (Coeff.cont p i.1)
  hbc i := yx_haar (Oct.continuous_scale i)
  hac i := zy_haar ((Coeff.cont p i.1).add continuous_const)

theorem Six.combine {F K H : (Triple → Triple) → Prop} (h : Six p t F)
    (k : Six p t K) (u : ∀ R, F R → K R → H R) : Six p t H where
  ha i := u _ (h.ha i) (k.ha i)
  hb i := u _ (h.hb i) (k.hb i)
  hc i := u _ (h.hc i) (k.hc i)
  hab i := u _ (h.hab i) (k.hab i)
  hbc i := u _ (h.hbc i) (k.hbc i)
  hac i := u _ (h.hac i) (k.hac i)

variable {G : Grid Triple D} (Q : G.Weights)

/-- Approximation by simultaneous fixed vectors. This is the property
(T) step. The gap used here is proved by a finite group calculation in
IUA41Angle and an orthogonal projection in IUA41Gap. -/
theorem projection (u : ∃ i, (p i).run = id)
    {R : (Triple → Triple) → Prop} (h : Six p t R)
    (same : ∀ f, R f → ∀ z, Set.range (G.label (f z)) = Set.range (G.label z))
    (agree : ∀ f, R f → ∀ z, Tendsto (fun n => variation (Q.q n (f z)) (Q.q n z))
      atTop (𝓝 0)) :
    ∃ w : ℕ → G.Hilb tripleHaar, (∀ n, Words p t ((G.pull tripleHaar).locks (w n))) ∧
      Tendsto (fun n => ‖Q.vec tripleHaar n - w n‖) atTop (𝓝 0) := by
  let P := G.pull tripleHaar
  have ok : Six p t P.ok :=
    (six_haar p t).combine h fun f hf hr => show G.OK tripleHaar f from ⟨hf, same f hr⟩
  obtain ⟨w,ha,hb,hc,lim⟩ := Gap.approx (P.act (A p t) ok.ha) (P.act B ok.hb) (P.act C ok.hc)
    (P.link (pairAB p t) ok.ha ok.hb ok.hab) (P.link pairBC ok.hb ok.hc ok.hbc)
    (P.link (pairAC p t) ok.ha ok.hc ok.hac) (Q.vec tripleHaar)
    (fun i => Q.almost (ok.ha i) (agree _ (h.ha i)))
    (fun i => Q.almost (ok.hb i) (agree _ (h.hb i)))
    (fun i => Q.almost (ok.hc i) (agree _ (h.hc i)))
  exact ⟨w, fun n => ⟨P.chain, u, fun i => ⟨ok.ha i, ha n i⟩, fun i => ⟨ok.hb i, hb n i⟩,
    fun i => ⟨ok.hc i, hc n i⟩⟩, lim⟩

theorem nonzero_fixed (u : ∃ i, (p i).run = id)
    {R : (Triple → Triple) → Prop} (h : Six p t R)
    (same : ∀ f, R f → ∀ z, Set.range (G.label (f z)) = Set.range (G.label z))
    (agree : ∀ f, R f → ∀ z, Tendsto (fun n => variation (Q.q n (f z)) (Q.q n z))
      atTop (𝓝 0)) :
    ∃ w : G.Hilb tripleHaar, Words p t ((G.pull tripleHaar).locks w) ∧ w ≠ 0 := by
  obtain ⟨w, hw, lim⟩ := projection Q u h same agree
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds zero_lt_one)).exists
  refine ⟨w n, hw n, fun e => ?_⟩
  change ‖Q.vec tripleHaar n - w n‖ < 1 at hn
  rw [e, sub_zero, Q.norm_vec] at hn
  exact (lt_irrefl _ hn)

end Shear
end IUA41

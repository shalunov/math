import SharpActualEMCrossRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Separation on the power set uses the assignment graphs to express crossing. -/
theorem sharp_actual_em_cross_good (V : ZFCModel.{0}) (C U W S T P : V.obj) :
    ∃ Good, ∀ L, V.mem L Good ↔ V.sub L P ∧ sharpEMCross V C U W S T L := by
  obtain ⟨Good,cut⟩ := V.cut (V.power P)
    (push C (push U (push W (push S (push T (V.env V.omega))))))
    (fun s => ∀ a b, V.Map a (s 6) (s 2) → V.Map b (s 6) (s 3) →
      (∀ h x y, V.mem h (s 6) → V.atPair a h x → V.atPair b h y → V.atPair (s 0) x y) →
      ∀ c, V.mem c (s 1) → (V.atPair (s 4) c a ↔ V.atPair (s 5) c b))
    (by repeat first | apply D.graph | apply D.atom | apply D.atPair | apply D.iff
                     | apply D.imp | apply D.every)
  refine ⟨Good,fun L => (cut L).trans (and_congr (V.laws.power_spec _ _) ?_)⟩
  constructor
  · intro all a b am bm row
    refine all a b am bm ?_
    intro h x y hw hx hy
    rw [← map_at am hx,← map_at bm hy]
    exact row h hw
  · intro all a b am bm row
    exact all a b am bm (fun h hw => row h _ _ hw (am.2 _ hw).2 (bm.2 _ hw).2)

/-- Points shared by both carriers whose diagonal pair can be added to every
crossing extension of R inside the product without losing crossing. -/
theorem sharp_actual_em_cross_stable {V : ZFCModel.{0}} {U W P : V.obj}
    (prod : V.Product U W P) (C S T R : V.obj) :
    ∃ H, ∀ x, V.mem x H ↔ V.mem x U ∧ V.mem x W ∧
      ∀ L M, V.sub L P → V.sub R L → sharpEMCross V C U W S T L → V.sub M P →
        (∀ i j, V.mem i U → V.mem j W →
          (V.atPair M i j ↔ V.atPair L i j ∨ i = x ∧ j = x)) →
        sharpEMCross V C U W S T M := by
  have diag (x : V.obj) (xu : V.mem x U) : V.atPair P x x ↔ V.mem x W := by
    constructor
    · intro xx
      obtain ⟨i,j,_,jw,e⟩ := (prod _).mp xx
      exact (ordered_inj (M := V) e).2.symm ▸ jw
    · exact fun xw => (prod _).mpr ⟨x,x,xu,xw,rfl⟩
  obtain ⟨Good,read⟩ := sharp_actual_em_cross_good V C U W S T P
  obtain ⟨H,cut⟩ := V.cut U (push P (push R (push Good (push U (V.env W)))))
    (fun s => V.atPair (s 1) (s 0) (s 0) ∧
      ∀ L M, V.mem L (s 3) → V.sub (s 2) L → V.sub M (s 1) →
        (∀ i j, V.mem i (s 4) → V.mem j (s 5) →
          (V.atPair M i j ↔ V.atPair L i j ∨ i = s 0 ∧ j = s 0)) →
        V.mem M (s 3))
    (by
      repeat first | apply D.atom | apply D.atPair | apply D.equal | apply D.both
                   | apply D.either | apply D.iff | apply D.imp | apply D.every)
  refine ⟨H,fun x => (cut x).trans (and_congr_right fun xu => and_congr (diag x xu) ?_)⟩
  constructor
  · intro h L M lp rl l mp ext
    exact ((read M).mp (h L M ((read L).mpr ⟨lp,l⟩) rl mp ext)).2
  · intro h L M gl rl mp ext
    obtain ⟨lp,l⟩ := (read L).mp gl
    exact (read M).mpr ⟨mp,h L M lp rl l mp ext⟩

end IU13B2.Dyadic.InternalTree.Loom

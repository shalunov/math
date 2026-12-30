import SharpActualEMTupleStep
import SharpActualEMSliceTruth

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U n s t : V.obj}

/-- Collect exactly the decoder ranks at which one pair of internal
assignments varies along the given tuples and disagrees on a literal
code. Only the four map graphs are needed to express variation. -/
theorem sharp_actual_em_bad_tuple (G : SharpEMDecoder V)
    (sm : V.Map s n U) (tm : V.Map t n U) (B i S : V.obj) :
    ∃ D, ∀ k, V.mem k D ↔ V.mem k V.omega ∧
      ∃ p a b, V.mem p G.C ∧ V.atPair G.K p k ∧ V.Map a V.omega U ∧ V.Map b V.omega U ∧
        (∀ h, V.mem h V.omega →
          sharpEMFrameVaries V B i n s t (V.app a h) (V.app b h)) ∧
        ¬ (V.atPair S p a ↔ V.atPair S p b) := by
  obtain ⟨D,read⟩ := V.cut V.omega
    (push G.C (push G.K (push U (push S (push n (push s (push t (push B (push i (V.env V.omega))))))))))
    (fun r => ∃ p a b, V.mem p (r 1) ∧ V.atPair (r 2) p (r 0) ∧
      V.Map a (r 10) (r 3) ∧ V.Map b (r 10) (r 3) ∧
      (∀ h x y, V.mem h (r 10) → V.atPair a h x → V.atPair b h y →
        (x = y ∧ (x = r 8 ∨ V.mem x (r 9))) ∨
          ∃ l, V.mem l (r 5) ∧ V.atPair (r 6) l x ∧ V.atPair (r 7) l y) ∧
      ¬ (V.atPair (r 4) p a ↔ V.atPair (r 4) p b))
    (by repeat first | apply D.graph | apply D.atom | apply D.atPair | apply D.equal
                     | apply D.both | apply D.either | apply D.iff | apply D.neg
                     | apply D.imp | apply D.some | apply D.every)
  refine ⟨D,fun k => (read k).trans (and_congr Iff.rfl ?_)⟩
  constructor
  · rintro ⟨p,a,b,pc,pk,am,bm,changeAt,fail⟩
    refine ⟨p,a,b,pc,pk,am,bm,fun h hw => ?_,fail⟩
    rcases changeAt h _ _ hw (am.2 _ hw).2 (bm.2 _ hw).2 with fixed|⟨l,ln,lx,ly⟩
    · exact .inl fixed
    · exact .inr ⟨l,ln,map_at sm lx,map_at tm ly⟩
  · rintro ⟨p,a,b,pc,pk,am,bm,changeAt,fail⟩
    refine ⟨p,a,b,pc,pk,am,bm,fun h x y hw hx hy => ?_,fail⟩
    rw [← map_at am hx,← map_at bm hy]
    rcases changeAt h hw with fixed|⟨l,ln,lx,ly⟩
    · exact .inl fixed
    · exact .inr ⟨l,ln,lx ▸ (sm.2 _ ln).2,ly ▸ (tm.2 _ ln).2⟩

end IU13B2.Dyadic.InternalTree.Loom

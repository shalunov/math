import SharpActualEMCrossFront
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {K W T n s t : V.obj}

/-- The fixed diagonal and the paired tuple values form an internal
relation without any requirement on the length of the two tuples. -/
theorem sharp_actual_em_cross_front_rel (K : V.obj) (sm : V.Map s n W) (tm : V.Map t n W) :
    ∃ R, V.Rel W W R (sharpEMCrossVaries V K n s t) := by
  obtain ⟨R,r⟩ := V.relate W W (push K (push n (push s (V.env t))))
    (fun z => (z 0 = z 1 ∧ V.mem (z 0) (z 2)) ∨
      ∃ h, V.mem h (z 3) ∧ V.atPair (z 4) h (z 0) ∧ V.atPair (z 5) h (z 1)) (by int16410)
  refine ⟨R,r.1,fun x y xw yw => (r.2 x y xw yw).trans ?_⟩
  constructor
  · rintro (fixed|⟨h,hn,hx,hy⟩)
    · exact .inl fixed
    · exact .inr ⟨h,hn,map_at sm hx,map_at tm hy⟩
  · rintro (fixed|⟨h,hn,hx,hy⟩)
    · exact .inl fixed
    · exact .inr ⟨h,hn,hx ▸ (sm.2 _ hn).2,hy ▸ (tm.2 _ hn).2⟩

/-- Separate the internal ranks witnessing disagreement, then use
Foundation to get agreement on every lower code and every varying pair. -/
theorem sharp_actual_em_cross_front_min (G : SharpEMDecoder V)
    (sm : V.Map s n W) (tm : V.Map t n W) (bad : ¬ sharpEMCrossFront V W K G.C T n s t) :
    ∃ p a b, V.mem p G.C ∧ sharpEMCrossPair V W K n s t a b ∧
      ¬ (V.atPair T p a ↔ V.atPair T p b) ∧
      ∀ c u v, V.mem c G.C → V.mem (V.app G.K c) (V.app G.K p) →
        sharpEMCrossPair V W K n s t u v → (V.atPair T c u ↔ V.atPair T c v) := by
  obtain ⟨R,r⟩ := sharp_actual_em_cross_front_rel K sm tm
  obtain ⟨X,cut⟩ := V.cut V.omega
    (push G.C (push G.K (push W (push T (push R (V.env V.omega))))))
    (fun z => ∃ p a b, V.mem p (z 1) ∧ V.atPair (z 2) p (z 0) ∧
      V.Map a (z 6) (z 3) ∧ V.Map b (z 6) (z 3) ∧
      (∀ h x y, V.mem h (z 6) → V.atPair a h x → V.atPair b h y → V.atPair (z 5) x y) ∧
      ¬ (V.atPair (z 4) p a ↔ V.atPair (z 4) p b))
    (by repeat first | apply D.graph | apply D.atom | apply D.atPair | apply D.both
                     | apply D.iff | apply D.neg | apply D.imp | apply D.some | apply D.every)
  have read (k) : V.mem k X ↔ V.mem k V.omega ∧
      ∃ p a b, V.mem p G.C ∧ V.atPair G.K p k ∧ sharpEMCrossPair V W K n s t a b ∧
        ¬ (V.atPair T p a ↔ V.atPair T p b) := by
    refine (cut k).trans (and_congr Iff.rfl ?_)
    constructor
    · rintro ⟨p,a,b,pc,pk,am,bm,rel,no⟩
      refine ⟨p,a,b,pc,pk,⟨am,bm,fun h hw => ?_⟩,no⟩
      exact (r.2 _ _ (am.2 _ hw).1 (bm.2 _ hw).1).mp
        (rel h _ _ hw (am.2 _ hw).2 (bm.2 _ hw).2)
    · rintro ⟨p,a,b,pc,pk,⟨am,bm,row⟩,no⟩
      refine ⟨p,a,b,pc,pk,am,bm,fun h x y hw hx hy => ?_,no⟩
      rw [← map_at am hx,← map_at bm hy]
      exact (r.2 _ _ (am.2 _ hw).1 (bm.2 _ hw).1).mpr (row h hw)
  have witness (p a b) (pc : V.mem p G.C) (ab : sharpEMCrossPair V W K n s t a b)
      (no : ¬ (V.atPair T p a ↔ V.atPair T p b)) : V.mem (V.app G.K p) X :=
    (read _).mpr ⟨(G.rank.2 _ pc).1,p,a,b,pc,(G.rank.2 _ pc).2,ab,no⟩
  have ne : X ≠ V.empty := by
    intro eq
    apply bad
    exact fun a b ab p pc => Classical.byContradiction fun no =>
      V.laws.empty_spec _ (eq ▸ witness p a b pc ab no)
  obtain ⟨k,kx,least⟩ := V.laws.foundation X ne
  obtain ⟨_,p,a,b,pc,pk,ab,no⟩ := (read k).mp kx
  exact ⟨p,a,b,pc,ab,no,fun c u v cc cp uv => Classical.byContradiction fun fail =>
    least _ (map_at G.rank pk ▸ cp) (witness c u v cc uv fail)⟩

end IU13B2.Dyadic.InternalTree.Loom

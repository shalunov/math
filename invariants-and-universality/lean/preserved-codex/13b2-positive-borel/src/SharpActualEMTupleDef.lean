import SharpActualEMFrameGood

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Replace the initial k coordinates of s by the corresponding entries
of z. The domain of the tuple is the original internal length n. -/
def sharpEMTupleMix (V : ZFCModel.{0}) (n s z k p : V.obj) :=
  ∀ h, V.mem h n → (V.mem h k → V.app p h = V.app z h) ∧
    (¬ V.mem h k → V.app p h = V.app s h)

def sharpEMTupleRead (V : ZFCModel.{0}) (B i n s a p d U : V.obj) :=
  V.Map p n U ∧ V.Map d V.omega U ∧
    ∀ h, V.mem h V.omega → sharpEMFrameVaries V B i n s p (V.app a h) (V.app d h)

private def emTupleMixGraph (V : ZFCModel.{0}) (n s z k p : V.obj) :=
  ∀ h x, V.mem h n → V.atPair p h x →
    (V.mem h k → V.atPair z h x) ∧ (¬ V.mem h k → V.atPair s h x)

private def emTupleReadGraph (V : ZFCModel.{0}) (o B i n s a p d U : V.obj) :=
  V.Map p n U ∧ V.Map d o U ∧
    ∀ h x y, V.mem h o → V.atPair a h x → V.atPair d h y →
      (x = y ∧ (x = B ∨ V.mem x i)) ∨
      ∃ l, V.mem l n ∧ V.atPair s l x ∧ V.atPair p l y

variable {V : ZFCModel.{0}} {U n s z a p d : V.obj}

private theorem emTupleMixGraphExact (sm : V.Map s n U) (zm : V.Map z n U)
    (pm : V.Map p n U) (k : V.obj) :
    emTupleMixGraph V n s z k p ↔ sharpEMTupleMix V n s z k p := by
  constructor
  · intro graph h hn
    obtain ⟨left,right⟩ := graph h _ hn (pm.2 h hn).2
    exact ⟨fun hk => (map_at zm (left hk)).symm,fun hk => (map_at sm (right hk)).symm⟩
  · intro mix h x hn hx
    obtain ⟨left,right⟩ := mix h hn
    rw [← map_at pm hx]
    exact ⟨fun hk => (left hk).symm ▸ (zm.2 _ hn).2,
      fun hk => (right hk).symm ▸ (sm.2 _ hn).2⟩

private theorem emTupleReadGraphExact (sm : V.Map s n U) (am : V.Map a V.omega U)
    (B i : V.obj) :
    emTupleReadGraph V V.omega B i n s a p d U ↔ sharpEMTupleRead V B i n s a p d U := by
  constructor
  · rintro ⟨pm,dm,read⟩
    refine ⟨pm,dm,fun h hw => ?_⟩
    rcases read h _ _ hw (am.2 _ hw).2 (dm.2 _ hw).2 with fixed|⟨l,ln,lx,ly⟩
    · exact .inl fixed
    · exact .inr ⟨l,ln,map_at sm lx,map_at pm ly⟩
  · rintro ⟨pm,dm,read⟩
    refine ⟨pm,dm,fun h x y hw hx hy => ?_⟩
    rw [← map_at am hx,← map_at dm hy]
    rcases read h hw with fixed|⟨l,ln,lx,ly⟩
    · exact .inl fixed
    · exact .inr ⟨l,ln,lx ▸ (sm.2 _ ln).2,ly ▸ (pm.2 _ ln).2⟩

/-- The bad indices form an actual internal subset of succ n. All
applications in the varying assignments and the mixed tuple are read
on their map domains. No predicate for the class of points is used. -/
theorem sharp_actual_em_bad_mix (sm : V.Map s n U) (zm : V.Map z n U)
    (am : V.Map a V.omega U) (B i c S : V.obj) :
    ∃ D, ∀ k, V.mem k D ↔ V.mem k (V.succ n) ∧
      ∃ p d, sharpEMTupleMix V n s z k p ∧ sharpEMTupleRead V B i n s a p d U ∧
        ¬ (V.atPair S c a ↔ V.atPair S c d) := by
  obtain ⟨D,read⟩ := V.cut (V.succ n)
    (push n (push s (push z (push a (push U (push B (push i (push c (push S (V.env V.omega))))))))))
    (fun r => ∃ p d, emTupleMixGraph V (r 1) (r 2) (r 3) (r 0) p ∧
      emTupleReadGraph V (r 10) (r 6) (r 7) (r 1) (r 2) (r 4) p d (r 5) ∧
        ¬ (V.atPair (r 9) (r 8) (r 4) ↔ V.atPair (r 9) (r 8) d))
    (by
      unfold emTupleMixGraph emTupleReadGraph
      repeat first | apply D.graph | apply D.atom | apply D.atPair | apply D.equal
                   | apply D.both | apply D.either | apply D.iff | apply D.neg
                   | apply D.imp | apply D.some | apply D.every)
  refine ⟨D,fun k => (read k).trans (and_congr Iff.rfl ?_)⟩
  constructor
  · rintro ⟨p,d,mix,r,fail⟩
    have h : sharpEMTupleRead V B i n s a p d U := (emTupleReadGraphExact sm am B i).mp r
    exact ⟨p,d,(emTupleMixGraphExact sm zm h.1 k).mp mix,h,fail⟩
  · rintro ⟨p,d,mix,r,fail⟩
    exact ⟨p,d,(emTupleMixGraphExact sm zm r.1 k).mpr mix,
      (emTupleReadGraphExact sm am B i).mpr r,fail⟩

end IU13B2.Dyadic.InternalTree.Loom

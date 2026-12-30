import SharpActualEMRealizingLevel
import SharpActualEMWordLift
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 27000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ σ τ L M i j a b u W O C E S n : V.obj}
variable {K : V.obj}

/-- Only the internally finite portion actually read must come from
the fixed part of the alphabet. -/
def sharpEMFixedPart (V : ZFCModel.{0}) (A γ a n : V.obj) :=
  ∀ h, V.mem h n → V.app a h = A ∨ V.mem (V.app a h) (V.succ γ)

/-- Fill all unused slots with the moving name. The first unused slot
can now be used by the new guard. -/
theorem sharp_actual_em_repoint (p : sharpEMRealizingLevel V A γ σ τ L M i u W)
    (am : V.Map a V.omega K) (fixed : sharpEMFixedPart V A γ a n) :
    ∃ b, V.Map b V.omega W ∧ (∀ h, V.mem h V.omega → V.mem h n → V.app b h = V.app a h) ∧
      ∀ h, V.mem h V.omega → ¬ V.mem h n → V.app b h = i := by
  obtain ⟨_,_,iw,aw,gw⟩ := p.height
  obtain ⟨b,r⟩ := V.relate V.omega W (push a (push n (V.env i)))
    (fun s => (V.mem (s 0) (s 3) ∧ V.atPair (s 2) (s 0) (s 1)) ∨
      (¬ V.mem (s 0) (s 3) ∧ s 1 = s 4)) (by int16410)
  change V.Rel V.omega W b (fun h x => (V.mem h n ∧ V.atPair a h x) ∨
    (¬ V.mem h n ∧ x = i)) at r
  have rwid (h) (_hw : V.mem h V.omega) (hn : V.mem h n) : V.mem (V.app a h) W :=
    (fixed h hn).elim (fun e => e.symm ▸ aw) (gw _)
  obtain ⟨bm,_⟩ := r.map (fun h hw => by
    by_cases hn : V.mem h n
    · exact ⟨_,rwid h hw hn,.inl ⟨hn,(am.2 _ hw).2⟩,
        fun _ _ q => q.elim (fun t => (map_at am t.2).symm) (fun t => (t.1 hn).elim)⟩
    · exact ⟨_,iw,.inr ⟨hn,rfl⟩,
        fun _ _ q => q.elim (fun t => (hn t.1).elim) And.right⟩)
  exact ⟨b,bm,fun h hw hn => map_at bm ((r.2 _ _ hw (rwid _ hw hn)).mpr
    (.inl ⟨hn,(am.2 _ hw).2⟩)),fun _ hw hn =>
    map_at bm ((r.2 _ _ hw iw).mpr (.inr ⟨hn,rfl⟩))⟩

/-- A guarded row uses slot n for the point and sees all earlier fixed
entries. The two filled assignments can be read by one literal word. -/
theorem sharp_actual_em_repoint_pair {v X Q D F T : V.obj}
    (p : sharpEMRealizingLevel V A γ σ τ L M i u W)
    (q : sharpEMRealizingLevel V A γ σ τ L M j v X)
    (f : sharpEMCutFrame V A u W O C E S) (g : sharpEMCutFrame V A v X Q D F T)
    (am : V.Map a V.omega K) (nw : V.mem n V.omega) (fixed : sharpEMFixedPart V A γ a n) :
    ∃ b b', V.Map b V.omega W ∧ V.Map b' V.omega X ∧
      (∀ h, V.mem h n → V.app a h = V.app b h) ∧
      (∀ h, V.mem h n → V.app a h = V.app b' h) ∧
      (∀ h, V.mem h V.omega → ¬ V.mem h n → V.app b h = i) ∧
      (∀ h, V.mem h V.omega → ¬ V.mem h n → V.app b' h = j) ∧
      ∀ c, V.mem c C → (V.atPair S c b ↔ V.atPair T c b') := by
  obtain ⟨b,bm,lo,hi⟩ := sharp_actual_em_repoint p am fixed
  obtain ⟨b',bm',lo',hi'⟩ := sharp_actual_em_repoint q am fixed
  have wn := V.omega_ord.1 _ nw
  refine ⟨_,_,bm,bm',fun h hn => (lo _ (wn _ hn) hn).symm,
    fun h hn => (lo' _ (wn _ hn) hn).symm,hi,hi',?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,r⟩ := p
  obtain ⟨_,_,_,_,_,_,_,_,r'⟩ := q
  intro c cc
  apply sharp_actual_em_word_lift r r' f g bm bm' _ cc
  intro h hw
  by_cases hn : V.mem h n
  · rw [lo _ hw hn,lo' _ hw hn]
    exact .inl ⟨rfl,fixed h hn⟩
  exact .inr ⟨hi _ hw hn,hi' _ hw hn⟩

end IU13B2.Dyadic.InternalTree.Loom

import ICLimsup
import ICLawSum
open IU842
noncomputable section
namespace IU843FO
universe u
set_option maxHeartbeats 1200000
variable {V : Type u} [S : L.Structure V] {z w X m f : V}

/-- Internal first Borel–Cantelli. The telescoping budget for index n is
1/(n+1) - 1/(n+2). Apply the internal union estimate with the zero law
as the first law, so the maximised score is the mass of the complement. -/
theorem null_limsup (h : ZF z w) (lm : law z w (allY X) m)
    (ff : fn f (N w) (allY X))
    (step : ∀ (n : NN h) b, G f n.val b → n.next.fee + mass h m b ≤ n.fee) :
    ∃ a, limsup w f a ∧ sub a X ∧ G m a z := by
  obtain ⟨o,lo,ho⟩ := h.nullLaw X
  have s (b : V) (bx : sub b X) : h.score X o m b = mass h m (h.remove X b) := by
    rw [ZF.score,ho b bx,zero_add]
  have ub (b : V) (bx : sub b X) : h.score X o m b ≤ mass h m X := by
    rw [s b bx]
    exact h.massMono lm (h.remSub _ _) (.refl _)
  have near (j : NN h) b (jb : G f j.val b) :
      mass h m X + j.next.fee ≤ h.score X o m b + j.fee := by
    have bx := (ff.typed jb).2
    rw [s b bx,← h.massComplement lm bx,add_comm (mass h m b),add_assoc,
      add_comm (mass h m b)]
    exact add_le_add le_rfl (step j b jb)
  obtain ⟨a,li,ma⟩ := h.maximizeLimsup lo lm _ ub ff near
  obtain ⟨ax,best⟩ := (h.maximizerIff lo lm).mp ma
  have zx : sub z X := fun i hi => (h.empty _ hi).elim
  have eq : h.remove X z = X := h.ext fun i =>
    (h.remDef X z i).trans (and_iff_left (h.empty i))
  have e := best z zx
  rw [s z zx,eq,s a ax,← h.massComplement lm ax] at e
  have zero : mass h m a = 0 :=
    le_antisymm (le_of_add_le_add_right (show mass h m a + mass h m (h.remove X a) ≤ 0 + mass h m (h.remove X a) by rw [zero_add]; exact e)) (Mass.nn _)
  have g := h.atMass lm ax
  rw [zero] at g
  exact ⟨a,li,ax,g⟩
end IU843FO

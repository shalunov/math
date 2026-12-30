import SharpActualEMCrossCritical
import SharpActualEMCrossTrial
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v σ L Y i j K O C E S W Q D F T a b c d U Z N P
  R n s t l p y x u : V.obj} {H : V.obj → Prop} {G : SharpEMDecoder V}

/-- It suffices to extend the *ordinal* alphabet by one new letter
at limit ordinals above both bounds. No step is required at a
successor, at omega or below the marked bound. -/
theorem SharpEMRealizationTest.cross_steps (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (iy : V.mem i Y) (f : sharpEMCutFrame V A i K O C E S)
    (cut : sharpEMCutFrame V A v W Q D F T) :
    sharpEMNegativeClosed G K W Q T ↔
    ∀ b, V.mem b i → V.mem γ b → V.mem V.omega b → (¬ ∃ e, V.mem e b ∧ b = V.succ e) →
      sharpEMCrossSegment V A K G.C S T b → sharpEMCrossSegment V A K G.C S T (V.succ b) := by
  constructor
  · intro closed b bi _ _ _ _ a am row
    apply (q.cross_ordinal G iy f cut).mp closed _ am
    intro h hw
    exact (row _ hw).imp_right fun e =>
      ((V.mem_succ _ _).mp e).elim (f.1.1.1 _ bi _) (fun eq => eq.symm ▸ bi)
  intro step
  apply Classical.byContradiction
  intro bad
  obtain ⟨b,bi,gb,wb,lim,old,fail,_⟩ := (q.cross_break G iy f cut).mp bad
  exact fail (step b bi gb wb lim old)

/-- The same least bad point and gap now carry two rank bounds,
a critical ordinal and the history closed alphabets. -/
def sharpEMCrossGap (G : SharpEMDecoder V) (A γ σ L Y v W Q T : V.obj)
    (H : V.obj → Prop) :=
  ∃ i K O C E S, V.mem i Y ∧ sharpEMCutFrame V A i K O C E S ∧
    sharpEMCrossVertical G A γ σ L i K E S W Q T H ∧
    (∀ j, V.mem j Y → V.mem j i → ∀ R Z B F P,
      sharpEMCutFrame V A j R Z B F P → sharpEMNegativeClosed G R W Q T) ∧
    ¬ sharpEMAdherent V H i ∧ V.mem i v ∧
    ∃ c, V.mem (V.succ c) i ∧
      ∀ j, V.mem (V.succ c) j → V.mem j i → ¬ V.mem j Y ∧ ¬ sharpEMAdherent V H j

theorem SharpEMRealizationTest.cross_gap (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (cut : sharpEMCutFrame V A v W Q D F T) :
    sharpEMVerticalGap G A γ σ L Y v W Q T H ↔ sharpEMCrossGap G A γ σ L Y v W Q T H := by
  constructor
  · rintro ⟨i,K,O,C,E,S,iy,f,old,rest⟩
    exact ⟨i,K,O,C,E,S,iy,f,(q.cross_vertical G iy f cut).mp
      ((q.vertical G iy f cut).mpr old),rest⟩
  rintro ⟨i,K,O,C,E,S,iy,f,bad,rest⟩
  exact ⟨i,K,O,C,E,S,iy,f,(q.vertical G iy f cut).mp
    ((q.cross_vertical G iy f cut).mpr bad),rest⟩

theorem SharpEMRealizationTest.cross_change (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (cut : sharpEMCutFrame V A v W Q D F T) :
    sharpEMFrontTrial G A Y W Q F T ↔ sharpEMCrossTrial G A Y W Q T := by
  rw [← q.front_trial G cut,sharp_actual_em_internal_frame_codes G cut.2]
  exact q.cross_trial G cut

end IU13B2.Dyadic.InternalTree.Loom

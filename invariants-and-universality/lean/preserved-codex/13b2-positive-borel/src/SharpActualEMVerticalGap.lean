import SharpActualEMVertical
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ σ τ L M i j u t U X K P r : V.obj}
  {w : Nat → V.obj} {H : V.obj → Prop}
variable {k v Y d n R O C E S Z B F T a : V.obj}
variable {p y m W Q D E' T' : V.obj}


/-- Minimality of the bad point and the original gap are kept. The
row witnessing vertical disagreement need not be the row minimizing
the input level. Both are at exactly the same point. -/
def sharpEMVerticalGap (G : SharpEMDecoder V) (A γ σ L Y v W Q T : V.obj)
    (H : V.obj → Prop) :=
  ∃ i K O C E S, V.mem i Y ∧ sharpEMCutFrame V A i K O C E S ∧
    sharpEMVertical G A γ σ L i K W Q T H ∧
    (∀ j, V.mem j Y → V.mem j i → ∀ R Z B F P,
      sharpEMCutFrame V A j R Z B F P → sharpEMNegativeClosed G R W Q T) ∧
    ¬ sharpEMAdherent V H i ∧ V.mem i v ∧
    ∃ c, V.mem (V.succ c) i ∧
      ∀ j, V.mem (V.succ c) j → V.mem j i → ¬ V.mem j Y ∧ ¬ sharpEMAdherent V H j

theorem SharpEMRealizationTest.vertical_gap (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (g : sharpEMCutFrame V A v W Q D F T) :
    sharpEMGapTrial G A γ σ L Y v W Q T H ↔ sharpEMVerticalGap G A γ σ L Y v W Q T H := by
  obtain ⟨I,_,test⟩ := sharp_actual_em_bounded_test G q.facts.bound q.facts.mark q.bound
    g.1.1 q.kv
  have ord (i) (iy : V.mem i Y) :=
    And.intro ((q.low i).mp iy).2 (q.facts.points _ ((q.low i).mp iy).1).2
  have eq := (test.isolated q.facts.bound q.facts.mark q.tail (.inl q.hv) ord).trans (q.gap G g)
  constructor
  · intro trial
    obtain ⟨N,cut⟩ := V.cut Y (V.env I) (fun s => ¬ V.mem (s 0) (s 1)) (by int16410)
    change ∀ i, V.mem i N ↔ V.mem i Y ∧ ¬ V.mem i I at cut
    have ne : N ≠ V.empty := by
      intro e
      apply eq.mp _ trial
      intro i iy
      exact Classical.byContradiction fun no => V.laws.empty_spec _ (e ▸ (cut i).mpr ⟨iy,no⟩)
    obtain ⟨i,ni,min⟩ := V.laws.foundation N ne
    obtain ⟨iy,out⟩ := (cut _).mp ni
    obtain ⟨ik,gi,lim⟩ := ord i iy
    obtain ⟨K,O,C,E,S,f⟩ := sharp_actual_em_cut_at A (q.ord iy).1
    have earlier (j) (jy : V.mem j Y) (ji : V.mem j i) : V.mem j I :=
      Classical.byContradiction fun no => min j ji ((cut j).mpr ⟨jy,no⟩)
    obtain ⟨c,b,_,_,_,_,_,_,bi,e,_,_,_,_,_,_,_,_,_,_,gap,_⟩ :=
      test.persistent q.facts.bound q.facts.mark q.tail (.inl q.hv) ik gi lim f out
    subst b
    refine ⟨i,K,O,C,E,S,iy,f,(q.vertical G iy f g).mp
      (fun cl => out ((test.return_at ik gi lim f g).mpr cl)),?_,
      (gap i bi ((V.mem_succ _ _).mpr (.inr rfl))).2,(q.ord iy).2.2.1,c,bi,?_⟩
    · intro j jy ji _ _ _ _ _ r
      obtain ⟨jk,gj,lj⟩ := ord j jy
      exact (test.return_at jk gj lj r g).mp (earlier _ jy ji)
    · intro j bj ji
      obtain ⟨no,off⟩ := gap j bj ((V.mem_succ _ _).mpr (.inl ji))
      exact ⟨fun jy => no (earlier _ jy ji),off⟩
  · rintro ⟨i,_,_,_,_,_,iy,f,dis,_⟩
    obtain ⟨ik,gi,lim⟩ := ord i iy
    exact Classical.byContradiction fun no => (q.vertical G iy f g).mpr dis
      ((test.return_at ik gi lim f g).mp (eq.mpr no _ iy))

end IU13B2.Dyadic.InternalTree.Loom

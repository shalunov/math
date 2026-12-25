import IUGregoryActualRawTaggedCutRootsBounded

universe tagD

namespace InvariantsUniversality.GregoryFragment
open Function

/-- The packet contains the precise already-formed negation root, the
test's existential root, its conjunction root, and its complete
source slice. Its first component is the value to project. -/
def RawTaggedNegCheckPacket {D : Type tagD} (R : D→D→Prop)
    (neg binder all cut index packet : D) : Prop :=
  ∃ out r k s m g,ModelsSetPair R packet out r ∧ ModelsSetPair R r k s ∧
    ModelsSetPair R s m g ∧ ModelsSetPair R out neg k ∧
    ModelsSetPair R k binder m ∧ ModelsSetPair R m all g ∧
    ∀ p,R p g ↔ ∃ row,R row cut ∧ ModelsSetPair R row index p

namespace DeltaFormula

def rawTaggedNegCheckInnerF {n : ℕ}
    (neg binder all cut index out k pair : Fin n) : DeltaFormula n :=
  bindActualPair pair fun up m g =>
    (actualPair (up out) (up neg) (up k)).and
      ((actualPair (up k) (up binder) m).and
        ((actualPair m (up all) g).and (rawTaggedCutRootsF (up cut) (up index) g)))

theorem realize_rawTaggedNegCheckInnerF {D : Type tagD} (R : D→D→Prop)
    {n : ℕ} (neg binder all cut index out k pair : Fin n) (v : Fin n→D) :
    (rawTaggedNegCheckInnerF neg binder all cut index out k pair).realize R v ↔
      ∃ m g,ModelsSetPair R (v pair) m g ∧ ModelsSetPair R (v out) (v neg) (v k) ∧
        ModelsSetPair R (v k) (v binder) m ∧ ModelsSetPair R m (v all) g ∧
        ∀ p,R p g↔∃ row,R row (v cut) ∧ ModelsSetPair R row (v index) p := by
  unfold rawTaggedNegCheckInnerF
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro a m b g
  simp only [DeltaFormula.realize,realize_actualPair,realize_rawTaggedCutRootsF,
    Fin.snoc_last,Fin.snoc_castSucc]

def rawTaggedNegCheckMiddleF {n : ℕ}
    (neg binder all cut index out pair : Fin n) : DeltaFormula n :=
  bindActualPair pair fun up k s =>
    rawTaggedNegCheckInnerF (up neg) (up binder) (up all) (up cut) (up index) (up out) k s

theorem realize_rawTaggedNegCheckMiddleF {D : Type tagD} (R : D→D→Prop)
    {n : ℕ} (neg binder all cut index out pair : Fin n) (v : Fin n→D) :
    (rawTaggedNegCheckMiddleF neg binder all cut index out pair).realize R v ↔
      ∃ k s,ModelsSetPair R (v pair) k s ∧
        ∃ m g,ModelsSetPair R s m g ∧ ModelsSetPair R (v out) (v neg) k ∧
          ModelsSetPair R k (v binder) m ∧ ModelsSetPair R m (v all) g ∧
          ∀ p,R p g↔∃ row,R row (v cut) ∧ ModelsSetPair R row (v index) p := by
  unfold rawTaggedNegCheckMiddleF
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro a k b s
  simp only [realize_rawTaggedNegCheckInnerF,Fin.snoc_last,Fin.snoc_castSucc]

def rawTaggedNegCheckPacketF {n : ℕ} (neg binder all cut index packet : Fin n) : DeltaFormula n :=
  bindActualPair packet fun up out r =>
    rawTaggedNegCheckMiddleF (up neg) (up binder) (up all) (up cut) (up index) out r

theorem realize_rawTaggedNegCheckPacketF {D : Type tagD} (R : D→D→Prop)
    {n : ℕ} (neg binder all cut index packet : Fin n) (v : Fin n→D) :
    (rawTaggedNegCheckPacketF neg binder all cut index packet).realize R v ↔
      RawTaggedNegCheckPacket R (v neg) (v binder) (v all) (v cut) (v index) (v packet) := by
  unfold rawTaggedNegCheckPacketF
  have read : (bindActualPair packet (fun up out r =>
      rawTaggedNegCheckMiddleF (up neg) (up binder) (up all) (up cut) (up index) out r)).realize R v ↔
      ∃ out r,ModelsSetPair R (v packet) out r ∧
        ∃ k s,ModelsSetPair R r k s ∧
          ∃ m g,ModelsSetPair R s m g ∧ ModelsSetPair R out (v neg) k ∧
            ModelsSetPair R k (v binder) m ∧ ModelsSetPair R m (v all) g ∧
            ∀ p,R p g↔∃ row,R row (v cut) ∧ ModelsSetPair R row (v index) p := by
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro a out b r
    simp only [realize_rawTaggedNegCheckMiddleF,Fin.snoc_last,Fin.snoc_castSucc]
  rw [read]
  constructor
  · rintro ⟨out,r,h,k,s,hr,m,g,hs,hn,hb,ha,all⟩
    exact ⟨out,r,k,s,m,g,h,hr,hs,hn,hb,ha,all⟩
  · rintro ⟨out,r,k,s,m,g,h,hr,hs,hn,hb,ha,all⟩
    exact ⟨out,r,h,k,s,hr,m,g,hs,hn,hb,ha,all⟩

end DeltaFormula

theorem actual_rawTaggedNegCheckPacket_exists {E : ℕ→ℕ→Bool}
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (sep : SeparatesBoundedPredicates (rawMem E)) (union : HasInternalUnion (rawMem E))
    (neg binder all cut index : ℕ) :
    ∃ packet,RawTaggedNegCheckPacket (rawMem E) neg binder all cut index packet := by
  obtain ⟨g,read⟩ := actual_tagged_cut_roots_in_model sep union cut index
  obtain ⟨m,hm⟩ := pair all g
  obtain ⟨k,hk⟩ := pair binder m
  obtain ⟨out,ho⟩ := pair neg k
  obtain ⟨s,hs⟩ := pair m g
  obtain ⟨r,hr⟩ := pair k s
  obtain ⟨packet,hp⟩ := pair out r
  exact ⟨packet,out,r,k,s,m,g,hp,hr,hs,ho,hk,hm,read⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawTaggedNegCheckPacketF
#print axioms InvariantsUniversality.GregoryFragment.actual_rawTaggedNegCheckPacket_exists

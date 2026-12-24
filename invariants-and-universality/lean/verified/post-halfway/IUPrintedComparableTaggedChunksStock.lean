import IUPrintedErasureRepeatRostersStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {b : Ordinal.{u}} {r : Rank b}

abbrev DecorationRow (r : Rank b) := PlacementRecord r→Bool

def emptyChunk : DecorationRow r := fun _=>false

def singletonChunk (P : PlacementRecord r) : DecorationRow r := fun Q=>decide (Q=P)

def taggedChunks (A : ℕ→DecorationRow r) : DecorationRow r :=
  fun P=>A P.1.unpair.1 (P.1.unpair.2,P.2)

theorem taggedChunks_read (A : ℕ→DecorationRow r) (n : ℕ) (P : PlacementRecord r) :
    taggedChunks A (Nat.pair n P.1,P.2)=A n P := by simp [taggedChunks]

theorem taggedChunks_mutual_iff (V : ∀ _p : Before r,ℕ→ℕ→Prop) (A B : ℕ→DecorationRow r) :
    PlacementRecord.Mutual V (taggedChunks A) (taggedChunks B) ↔
      ∀ n,PlacementRecord.Mutual V (A n) (B n) := by
  constructor
  · intro h n
    constructor
    · intro P hP
      obtain ⟨Q,hQ,hM⟩ := h.1 (Nat.pair n P.1,P.2) (by simpa [taggedChunks_read] using hP)
      have hN := congrArg Nat.unpair hM.1
      simp only [Nat.unpair_pair] at hN
      refine ⟨(Q.1.unpair.2,Q.2),?_,(Prod.mk.inj hN).2,hM.2⟩
      exact (congrArg (fun w=> B w (Q.1.unpair.2,Q.2)=true) (Prod.mk.inj hN).1).mpr hQ
    · intro Q hQ
      obtain ⟨P,hP,hM⟩ := h.2 (Nat.pair n Q.1,Q.2) (by simpa [taggedChunks_read] using hQ)
      have hN := congrArg Nat.unpair hM.1
      simp only [Nat.unpair_pair] at hN
      refine ⟨(P.1.unpair.2,P.2),?_,(Prod.mk.inj hN).2,hM.2⟩
      exact (congrArg (fun w=> A w (P.1.unpair.2,P.2)=true) (Prod.mk.inj hN).1).mp hP
  · intro h
    constructor
    · intro P hP
      let n := P.1.unpair.1
      let k := P.1.unpair.2
      obtain ⟨Q,hQ,hM⟩ := (h n).1 (k,P.2) hP
      refine ⟨(Nat.pair n Q.1,Q.2),by simpa [taggedChunks_read] using hQ,?_,hM.2⟩
      exact (Nat.pair_unpair P.1).symm.trans (congrArg (Nat.pair n) hM.1)
    · intro Q hQ
      let n := Q.1.unpair.1
      let k := Q.1.unpair.2
      obtain ⟨P,hP,hM⟩ := (h n).2 (k,Q.2) hQ
      refine ⟨(Nat.pair n P.1,P.2),by simpa [taggedChunks_read] using hP,?_,hM.2⟩
      exact (congrArg (Nat.pair n) hM.1).trans (Nat.pair_unpair Q.1)

theorem singletonChunk_mutual_iff (V : ∀ _p : Before r,ℕ→ℕ→Prop) (P Q : PlacementRecord r) :
    PlacementRecord.Mutual V (singletonChunk P) (singletonChunk Q) ↔ PlacementRecord.Match V P Q := by
  constructor
  · intro h
    obtain ⟨U,hU,hM⟩ := h.1 P (by simp [singletonChunk])
    have e : U=Q := of_decide_eq_true hU
    exact e ▸ hM
  · intro h
    exact ⟨fun U hU=>⟨Q,by simp [singletonChunk],(show U=P from of_decide_eq_true hU).symm ▸ h⟩,
      fun U hU=>⟨P,by simp [singletonChunk],(show U=Q from of_decide_eq_true hU).symm ▸ h⟩⟩

theorem emptyChunk_mutual (V : ∀ _p : Before r,ℕ→ℕ→Prop) :
    PlacementRecord.Mutual V (emptyChunk : DecorationRow r) emptyChunk := by
  constructor <;> intro P h <;> simp [emptyChunk] at h

def redirectChunk (f : ∀ _p : Rank b,ℕ→ℕ) (A : DecorationRow r) : DecorationRow r :=
  fun Q=>decide (∃ P : PlacementRecord r,A P=true ∧ rewriteRecord f P=Q)

theorem redirectChunk_mutual_iff (V : ∀ _p : Before r,ℕ→ℕ→Prop)
    (f : ∀ _p : Rank b,ℕ→ℕ) (A B : DecorationRow r) :
    PlacementRecord.Mutual V (redirectChunk f A) (redirectChunk f B) ↔
      PlacementRecord.Mutual (fun q i j=>V q (f q.1 i) (f q.1 j)) A B := by
  have hM (P Q : PlacementRecord r) :
      PlacementRecord.Match V (rewriteRecord f P) (rewriteRecord f Q) ↔
        PlacementRecord.Match (fun q i j=>V q (f q.1 i) (f q.1 j)) P Q := by
    unfold PlacementRecord.Match
    rw [show (rewriteRecord f P).2=P.2.map (fun p=>(p.1,f p.1.1 p.2)) from rfl,
      show (rewriteRecord f Q).2=Q.2.map (fun p=>(p.1,f p.1.1 p.2)) from rfl,
      List.forall₂_map_left_iff,List.forall₂_map_right_iff]
    have hV' (p q : PlacementReference r) :
        PlacementReference.Match V (p.1,f p.1.1 p.2) (q.1,f q.1.1 q.2) ↔
          PlacementReference.Match (fun q i j=>V q (f q.1 i) (f q.1 j)) p q := by
      by_cases h : p.1=q.1 <;> simp [PlacementReference.Match,h]
    exact and_congr_right' ⟨fun h=>h.imp (fun p q h=>(hV' p q).mp h),
      fun h=>h.imp (fun p q h=>(hV' p q).mpr h)⟩
  constructor
  · intro h
    constructor
    · intro P hp
      obtain ⟨Q,hq,h⟩ := h.1 (rewriteRecord f P) (decide_eq_true ⟨P,hp,rfl⟩)
      obtain ⟨U,hu,rfl⟩ := of_decide_eq_true hq
      exact ⟨U,hu,(hM _ _).mp h⟩
    · intro Q hq
      obtain ⟨P,hp,h⟩ := h.2 (rewriteRecord f Q) (decide_eq_true ⟨Q,hq,rfl⟩)
      obtain ⟨U,hu,rfl⟩ := of_decide_eq_true hp
      exact ⟨U,hu,(hM _ _).mp h⟩
  · intro h
    constructor
    · intro P hp
      obtain ⟨U,hu,rfl⟩ := of_decide_eq_true hp
      obtain ⟨Q,hq,hm⟩ := h.1 U hu
      exact ⟨rewriteRecord f Q,decide_eq_true ⟨Q,hq,rfl⟩,(hM _ _).mpr hm⟩
    · intro Q hq
      obtain ⟨U,hu,rfl⟩ := of_decide_eq_true hq
      obtain ⟨P,hp,hm⟩ := h.2 U hu
      exact ⟨rewriteRecord f P,decide_eq_true ⟨P,hp,rfl⟩,(hM _ _).mpr hm⟩

theorem measurable_decide_row {X : Type*} [MeasurableSpace X] {R : X→Prop}
    (h : MeasurableSet {x | R x}) : Measurable (fun x=>decide (R x)) := by
  have e : (fun x=>decide (R x)) = {x | R x}.piecewise (fun _=>true) (fun _=>false) := by
    funext x
    by_cases H : R x <;> simp [Set.piecewise,H]
  rw [e]
  exact Measurable.piecewise h measurable_const measurable_const

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.taggedChunks_mutual_iff
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.redirectChunk_mutual_iff

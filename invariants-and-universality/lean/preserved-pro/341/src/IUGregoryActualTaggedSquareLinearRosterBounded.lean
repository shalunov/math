import IUGregoryActualTaggedSquareLinearRoster

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment.DeltaFormula

def rawBothPairCoordinatesInF {n : ℕ} (p bound : Fin n) : DeltaFormula n :=
  bindActualPair p (fun u x y => (DeltaFormula.mem x (u bound)).and (DeltaFormula.mem y (u bound)))

theorem realize_rawBothPairCoordinatesInF {D : Type u} (R : D→D→Prop)
    {n : ℕ} (p bound : Fin n) (v : Fin n→D) :
    (rawBothPairCoordinatesInF p bound).realize R v ↔
      ∃ x y, ModelsSetPair R (v p) x y ∧ R x (v bound) ∧ R y (v bound) :=
  realize_bindActualPair_of_exactRead R p _ v _ (fun u x w y => by
    simp only [DeltaFormula.realize,Fin.snoc_last,Fin.snoc_castSucc])

def rawSquareLinearMemberF {n : ℕ} (s a b z o t p : Fin n) : DeltaFormula n :=
  bindActualPair p (fun u tag payload =>
    ((DeltaFormula.equal tag (u z)).and (rawBothPairCoordinatesInF payload (u s))).bOr
      (((DeltaFormula.equal tag (u o)).and (DeltaFormula.mem payload (u a))).bOr
        ((DeltaFormula.equal tag (u t)).and (DeltaFormula.mem payload (u b)))))

/-- Nondependent raw statement of one tagged roster membership.
The later subtype witness is introduced after reading the actual
outer bounded quantifier, not during dependent simp. -/
def RawSquareLinearMemberRead {D : Type u} (R : D→D→Prop) (s a b z o t p : D) : Prop :=
  ∃ tag q, ModelsSetPair R p tag q ∧
    ((tag=z ∧ ∃ x y, ModelsSetPair R q x y ∧ R x s ∧ R y s) ∨
      (tag=o ∧ R q a) ∨ (tag=t ∧ R q b))

theorem realize_rawSquareLinearMemberF_raw {D : Type u} (R : D→D→Prop)
    {n : ℕ} (s a b z o t p : Fin n) (v : Fin n→D) :
    (rawSquareLinearMemberF s a b z o t p).realize R v ↔
      RawSquareLinearMemberRead R (v s) (v a) (v b) (v z) (v o) (v t) (v p) := by
  unfold rawSquareLinearMemberF RawSquareLinearMemberRead
  refine realize_bindActualPair_of_exactRead R p _ v _ ?_
  intro i x j y
  simp only [realize_bOr,DeltaFormula.realize,realize_rawBothPairCoordinatesInF,
    Fin.snoc_last,Fin.snoc_castSucc]

theorem rawSquareLinearMemberRead_iff {D : Type u} (R : D→D→Prop)
    (s a b z o t p : D) :
    RawSquareLinearMemberRead R s a b z o t p ↔
      ∃ c : RawSquareLinearSlots R s a b, RawSquareLinearPack R z o t c p := by
  unfold RawSquareLinearMemberRead
  constructor
  · rintro ⟨tag,q,hq,ht | (ht | ht)⟩
    · obtain ⟨rfl,x,y,hxy,hx,hy⟩ := ht
      exact ⟨.inl (⟨x,hx⟩,⟨y,hy⟩),q,hxy,hq⟩
    · exact ⟨.inr (.inl ⟨q,ht.2⟩),ht.1 ▸ hq⟩
    · exact ⟨.inr (.inr ⟨q,ht.2⟩),ht.1 ▸ hq⟩
  · rintro ⟨c,hc⟩
    rcases c with ⟨x,y⟩ | (x | y)
    · obtain ⟨q,h1,h2⟩ := hc
      exact ⟨z,q,h2,Or.inl ⟨rfl,x.val,y.val,h1,x.property,y.property⟩⟩
    · exact ⟨o,x.val,hc,Or.inr (Or.inl ⟨rfl,x.property⟩)⟩
    · exact ⟨t,y.val,hc,Or.inr (Or.inr ⟨rfl,y.property⟩)⟩

theorem realize_rawSquareLinearMemberF {D : Type u} (R : D→D→Prop)
    {n : ℕ} (s a b z o t p : Fin n) (v : Fin n→D) :
    (rawSquareLinearMemberF s a b z o t p).realize R v ↔
      ∃ c : RawSquareLinearSlots R (v s) (v a) (v b),
        RawSquareLinearPack R (v z) (v o) (v t) c (v p) :=
  (realize_rawSquareLinearMemberF_raw R s a b z o t p v).trans
    (rawSquareLinearMemberRead_iff R (v s) (v a) (v b) (v z) (v o) (v t) (v p))

def rawTaggedSquareTupleF {n : ℕ} (z x y p : Fin n) : DeltaFormula n :=
  bindActualPair p (fun u tag q => (DeltaFormula.equal tag (u z)).and (actualPair q (u x) (u y)))

theorem realize_rawTaggedSquareTupleF {D : Type u} (R : D→D→Prop)
    {n : ℕ} (z x y p : Fin n) (v : Fin n→D) :
    (rawTaggedSquareTupleF z x y p).realize R v ↔
      ∃ q, ModelsSetPair R q (v x) (v y) ∧ ModelsSetPair R (v p) (v z) q := by
  have h := realize_bindActualPair_of_exactRead R p
    (fun u tag q => (DeltaFormula.equal tag (u z)).and (actualPair q (u x) (u y)))
    v (fun tag q => tag=v z ∧ ModelsSetPair R q (v x) (v y))
    (fun i tag j q => by simp only [DeltaFormula.realize,realize_actualPair,
      Fin.snoc_last,Fin.snoc_castSucc])
  rw [rawTaggedSquareTupleF,h]
  exact ⟨fun ⟨tag,q,hp,e,hq⟩ => ⟨q,hq,e ▸ hp⟩,
    fun ⟨q,hq,hp⟩ => ⟨v z,q,hp,rfl,hq⟩⟩

def rawTaggedSquareCoverageF {n : ℕ} (s z bag : Fin n) : DeltaFormula n :=
  bAll s (fun u x => bAll (u s) (fun v y => bExists (v (u bag)) (fun w p =>
    rawTaggedSquareTupleF (w (v (u z))) (w (v x)) (w y) p)))

def rawTaggedLinearCoverageF {n : ℕ} (a o bag : Fin n) : DeltaFormula n :=
  bAll a (fun u x => bExists (u bag) (fun v p => actualPair p (v (u o)) (v x)))

def rawSquareLinearRosterF {n : ℕ} (s a b z o t bag : Fin n) : DeltaFormula n :=
  (bAll bag (fun u p => rawSquareLinearMemberF (u s) (u a) (u b) (u z) (u o) (u t) p)).and
    ((rawTaggedSquareCoverageF s z bag).and
      ((rawTaggedLinearCoverageF a o bag).and (rawTaggedLinearCoverageF b t bag)))

theorem realize_rawSquareLinearRosterF {D : Type u} (R : D→D→Prop)
    {n : ℕ} (s a b z o t bag : Fin n) (v : Fin n→D) :
    (rawSquareLinearRosterF s a b z o t bag).realize R v ↔
      RawSquareLinearRoster R (v s) (v a) (v b) (v z) (v o) (v t) (v bag) := by
  simp only [rawSquareLinearRosterF,rawTaggedSquareCoverageF,rawTaggedLinearCoverageF,
    DeltaFormula.realize,realize_bAll,realize_bExists,realize_rawSquareLinearMemberF_raw,
    realize_rawTaggedSquareTupleF,realize_actualPair,Fin.snoc_last,Fin.snoc_castSucc]
  constructor
  · rintro ⟨rows,square,left,right⟩
    refine ⟨fun p hp => (rawSquareLinearMemberRead_iff R _ _ _ _ _ _ _).mp (rows p hp),?_⟩
    rintro (⟨x,y⟩ | (x | y))
    · exact square x.val x.property y.val y.property
    · exact left x.val x.property
    · exact right y.val y.property
  · intro h
    exact ⟨fun p hp => (rawSquareLinearMemberRead_iff R _ _ _ _ _ _ _).mpr (h.rows p hp),
      fun x hx y hy => h.all (.inl (⟨x,hx⟩,⟨y,hy⟩)),
      fun x hx => h.all (.inr (.inl ⟨x,hx⟩)),
      fun y hy => h.all (.inr (.inr ⟨y,hy⟩))⟩

end InvariantsUniversality.GregoryFragment.DeltaFormula

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawSquareLinearRosterF

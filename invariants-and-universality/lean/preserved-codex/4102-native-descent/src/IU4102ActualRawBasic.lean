import IU4102RawCoordinateIndex
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def RawCylinder (X i k n m U : V) : Prop :=
  ∀ D, D ∈ U ↔ D ∈ X ∧ RawTest D i k n m

def rawCylinderF (X i k n m U : Nat) : F :=
  .all (iffF (.mem 0 (U+1))
    (both (.mem 0 (X+1)) (rawTestF 0 (i+1) (k+1) (n+1) (m+1))))

theorem rawCylinderS (s : Nat → V) (X i k n m U : Nat) :
    sat (rawCylinderF X i k n m U) s ↔ RawCylinder (s X) (s i) (s k) (s n) (s m) (s U) := by
  simp only [rawCylinderF,RawCylinder,sat,iffS,andS,rawTestS,push]

theorem rawCylinderExists (H : ZF V) (X i k n m : V) :
    ∃ U, ∀ V', RawCylinder X i k n m V' ↔ V' = U := by
  obtain ⟨U,e⟩ := sep H X (fun D => RawTest D i k n m) (rawTestF 0 1 2 3 4)
    (push i (push k (push n fun _ => m))) (by intro; simp only [rawTestS,push])
  exact ⟨U,fun V' => ⟨fun h => ext H fun D => (h D).trans (e D).symm,fun h => h.symm ▸ e⟩⟩

def IndexedRawCylinder (X I S z u v t j U : V) : Prop :=
  (∃ i k n m, CoordinateRead I S z u v t j i k n m ∧ RawCylinder X i k n m U) ∨
  ((¬ ∃ i k n m, CoordinateRead I S z u v t j i k n m) ∧ U = X)

def indexedRawCylinderF (X I S z u v t j U : Nat) : F :=
  alt (ex <| ex <| ex <| ex <|
    both (coordinateReadF (I+4) (S+4) (z+4) (u+4) (v+4) (t+4) (j+4) 3 2 1 0)
      (rawCylinderF (X+4) 3 2 1 0 (U+4)))
    (both (.imp (ex (ex (ex (ex (coordinateReadF (I+4) (S+4) (z+4) (u+4) (v+4)
      (t+4) (j+4) 3 2 1 0))))) .bot) (.eq U X))

theorem indexedRawCylinderS (s : Nat → V) (X I S z u v t j U : Nat) :
    sat (indexedRawCylinderF X I S z u v t j U) s ↔ IndexedRawCylinder
      (s X) (s I) (s S) (s z) (s u) (s v) (s t) (s j) (s U) := by
  simp only [indexedRawCylinderF,IndexedRawCylinder,orS,andS,exS,coordinateReadS,rawCylinderS,
    sat,push,Not]

theorem indexedRawCylinderExists (H : ZF V) {w a X I S z u v t : V}
    (plan : CoordinatePlan w a I S z u v t) (j : V) :
    ∃ U, ∀ V', IndexedRawCylinder X I S z u v t j V' ↔ V' = U := by
  by_cases h : ∃ i k n m, CoordinateRead I S z u v t j i k n m
  · obtain ⟨i,k,n,m,co⟩ := h
    obtain ⟨U,eu⟩ := rawCylinderExists H X i k n m
    refine ⟨U,fun V' => ⟨?_,fun e => .inl ⟨i,k,n,m,co,(eu V').mpr e⟩⟩⟩
    rintro (⟨i',k',n',m',co',cy⟩|⟨no,_⟩)
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := plan.unique j i' k' n' m' i k n m co' co
      exact (eu V').mp cy
    · exact (no ⟨i,k,n,m,co⟩).elim
  · exact ⟨X,fun V' => ⟨fun e => e.elim (fun ⟨i,k,n,m,c,_⟩ => (h ⟨i,k,n,m,c⟩).elim)
      And.right,fun e => .inr ⟨h,e⟩⟩⟩

/-- The actual nominal Basic presentation of the raw full product is
given by its coordinate cylinders. The stock Basic API asks for a
countable cover which separates points, not a proof of canonization. -/
theorem actualRawBasic (H : ZF V) {w a X : V} (hw : omega w) (ad : AD w)
    (cnt : emb (el a) (el w)) (hX : ∀ D, D ∈ X ↔ RawAddressData w a D) :
    ∃ B I S z u v t, Basic w X B ∧ CoordinatePlan w a I S z u v t ∧
      ∀ j U, val B j U ↔ j ∈ w ∧ IndexedRawCylinder X I S z u v t j U := by
  obtain ⟨I,S,z,u,v,t,pl⟩ := actualCoordinatePlan H hw ad cnt
  obtain ⟨B,b,eB⟩ := makeGraph (A := el w) (B := fun U => sub U X) H
    ⟨w,fun _ => Iff.rfl⟩ (IndexedRawCylinder X I S z u v t)
    (ex (both (pairF 1 2 0) (indexedRawCylinderF 3 4 5 6 7 8 9 2 0)))
    (push X (push I (push S (push z (push u (push v fun _ => t))))))
    (by intros; simp only [exS,andS,pairS,indexedRawCylinderS,push])
    (by
      rintro j U _ (⟨_,_,_,_,_,r⟩|⟨_,r⟩) D h
      · exact ((r D).mp h).1
      · exact r ▸ h)
    (fun j _ => indexedRawCylinderExists H pl j)
  refine ⟨B,I,S,z,u,v,t,⟨b,?_,?_⟩,pl,eB⟩
  · intro D dX
    have root : ¬ ∃ i k n m, CoordinateRead I S z u v t z i k n m := by
      rintro ⟨_,_,_,_,q,_,_,sz,_,_,_,_,_,_⟩
      exact pl.root.2 q ((sz q).mpr (.inr rfl))
    exact ⟨z,pl.root.1,X,(eB z X).mpr ⟨pl.root.1,.inr ⟨root,rfl⟩⟩,dX⟩
  · intro D E dX eX all
    refine rawCoordinatesSeparate H hw ((hX D).mp dX) ((hX E).mp eX) ?_
    intro i k n m ia kw nw mw
    obtain ⟨j,jw,co⟩ := pl.onto i k n m ia kw nw mw
    obtain ⟨U,eu⟩ := rawCylinderExists H X i k n m
    have ju := (eB j U).mpr ⟨jw,.inl ⟨i,k,n,m,co,(eu U).mpr rfl⟩⟩
    have test (V' : V) (vX : V' ∈ X) : row B j V' ↔ RawTest V' i k n m := by
      refine ⟨?_,fun r => ⟨U,ju,((eu U).mpr rfl V').mpr ⟨vX,r⟩⟩⟩
      rintro ⟨U',jU',vU'⟩
      have uEq := unique b jU' ju
      subst U'
      exact (((eu U).mpr rfl V').mp vU').2
    exact (test D dX).symm.trans ((all j jw).trans (test E eX))

/-- A complete no-layout-premise raw source and its literal Basic code.
The target quotient Y is still the genuine raw quotient, not identified
definitionally with the separate tower row Q_a. -/
theorem actualAddressedBasicSource (H : ZF V) {w a : V} (hw : omega w)
    (ad : AD w) (ha : ord a) (countable : emb (el a) (el w)) :
    ∃ L C E Q W P X A G K M B F' R Y q U,
      ladder w a L ∧ SpacedLadders w a L ∧ tower w a L C E Q ∧
      PhysicalWordBijections w a L W ∧ RawAddressLayout w a L W P ∧
      (∀ D, D ∈ X ↔ RawAddressData w a D) ∧ Basic w X U ∧ fam B (el X) ∧
      (∀ D J, val B D J ↔ D ∈ X ∧ RawEvaluation w C a L W A G K M P D J) ∧
      RankLabels X a F' ∧ fam R (el a) ∧ LabelQuotient X Y a F' q ∧
      (∀ j D U, le j a → D ∈ X → U ∈ X →
        (meet R j D U ↔ ∀ i, i ∈ j → EvaluatedMatch B E i D U)) := by
  obtain ⟨L,C,E,Q,W,P,X,A,G,K,M,B,F',R,Y,q,l,sp,_,tw,hW,lay,hX,hb,eb,hf,hr,hq,_,cuts,_⟩ :=
    actualAddressUniverse H hw ad ha countable
  obtain ⟨U,_,_,_,_,_,_,u,_,_⟩ := actualRawBasic H hw ad countable hX
  exact ⟨L,C,E,Q,W,P,X,A,G,K,M,B,F',R,Y,q,U,l,sp,tw,hW,lay,hX,u,hb,eb,hf,hr,hq,cuts⟩

end IU4102.Native

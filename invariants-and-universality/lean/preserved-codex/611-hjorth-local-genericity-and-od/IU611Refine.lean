import IU611Saturation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open IU16410
noncomputable section
namespace IU611.Hjorth
universe u
open IU611.L IU611.Martin
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}


variable {u : M.obj}

theorem conditionReal (k : BadSet M c r u a) (h : Conditions M u a s)
    (hp : M.mem p s) : M.sub p c := by
  intro x hx
  obtain ⟨_,l⟩ := (k _).mp (((h _).mp hp).1 _ hx)
  exact l.1

theorem restrictBits (h : Conditions M u a s) (hp : M.mem p s) (hx : M.mem x p)
    (hi : M.mem i M.omega) (hj : M.mem j M.omega) (e : M.atPair x i j) :
    ∃ b, M.mem b s ∧ M.sub b p ∧ M.mem x b ∧ ∀ y, M.mem y b → M.atPair y i j := by
  obtain ⟨q,l⟩ := separate p (P:=fun y => M.atPair y i j) (by repeat' foStep)
  have xq := (l _).mpr ⟨hx,e⟩
  have sub : M.sub q p := fun _ w => ((l _).mp w).1
  obtain ⟨pa,_,op⟩ := (h _).mp hp
  refine ⟨q,(h _).mpr ⟨fun _ w => pa _ (sub _ w),fun b => z.empty_spec _ (b ▸ xq),?_⟩,
    sub,xq,fun _ w => ((l _).mp w).2⟩
  apply odFromThree op (ordinalOD u u (natOrdinal hi)) (ordinalOD u u (natOrdinal hj))
    (P:=fun p i j q => ∀ y, M.mem y q ↔ M.mem y p ∧ M.atPair y i j)
  · intro α E P I J Q vp vi vj vq;repeat' pureStep
  exact fun t => ⟨fun k => z.ext _ _ (fun i => (k i).trans (l i).symm),fun e => e.symm ▸ l⟩

theorem cutAt (hc : Cantor M c) (k : BadSet M c r u a) (h : Conditions M u a s)
    (hp : M.mem p s) (hx : M.mem x p) (hi : M.mem i M.omega) :
    ∃ b, M.mem b s ∧ M.sub b p ∧ M.mem x b ∧
      ∀ y, M.mem y b → M.atPair y i (M.app x i) := by
  have m := cantorBaire hc (conditionReal k h hp _ hx)
  exact restrictBits h hp hx hi (m.2 _ hi).1 (m.2 _ hi).2

theorem diffBit (hc : Cantor M c) (hx : M.mem x c) (hy : M.mem y c) (ne : x ≠ y) :
    ∃ i, M.mem i M.omega ∧ M.app x i ≠ M.app y i := by
  apply Classical.byContradiction
  intro none
  apply ne
  exact graphExt (graph ((hc _).mp hx)) (graph ((hc _).mp hy))
    (fun _ hi => Classical.byContradiction fun e => none ⟨_,hi,e⟩)

theorem conditionMeet (h : Conditions M u a s) (hp : M.mem p s) (hq : M.mem q s)
    (hx : M.mem x p) (hy : M.mem x q) :
    ∃ b, M.mem b s ∧ M.sub b p ∧ M.sub b q ∧ M.mem x b := by
  obtain ⟨b,l⟩ := separate p (P:=fun y => M.mem y q) (by repeat' foStep)
  have v := (l _).mpr ⟨hx,hy⟩
  have sub : M.sub b p := fun _ e => ((l _).mp e).1
  obtain ⟨pa,_,op⟩ := (h _).mp hp
  refine ⟨b,(h _).mpr ⟨fun _ w => pa _ (sub _ w),fun t => z.empty_spec _ (t ▸ v),?_⟩,
    sub,fun _ w => ((l _).mp w).2,v⟩
  apply odFromTwo op ((h _).mp hq).2.2 (P:=fun p q b => ∀ y, M.mem y b ↔ M.mem y p ∧ M.mem y q)
  · intro α E P Q B vp vq vb;repeat' pureStep
  exact fun t => ⟨fun k => z.ext _ _ (fun i => (k i).trans (l i).symm),fun e => e.symm ▸ l⟩

theorem distinctLink (hc : Cantor M c) (e : EquivalenceOn M c r)
    (od : OD M u u r) (k : BadSet M c r u a) (h : Conditions M u a s)
    (hp : M.mem p s) (hq : M.mem q s) (l : Link M r p q) :
    ∃ x y, M.mem x p ∧ M.mem y q ∧ M.atPair r x y ∧ x ≠ y := by
  obtain ⟨x,y,hx,hy,g⟩ := l
  by_cases ne : x = y
  · subst y
    obtain ⟨b,hb,bp,bq,xb⟩ := conditionMeet h hp hq hx hy
    obtain ⟨w,hw,t⟩ := twinInCondition hc e od k h hb xb
    have ne : x ≠ w := fun eq => t.2.2.1 (eq ▸ e.2.1 _ t.1)
    obtain ⟨i,hi,neq⟩ := diffBit hc t.1 t.2.1 ne
    obtain ⟨d,hd,db,xd,cut⟩ := cutAt hc k h hb xb hi
    obtain ⟨_,sat,inv,o,m⟩ := saturate hc e od (conditionReal k h hd) ((h _).mp hd).2.2 xd
    obtain ⟨y,yd,j⟩ := ((sat _).mp ((t.2.2.2 _ inv o).mp m)).2
    refine ⟨y,w,bp _ (db _ yd),bq _ hw,j,?_⟩
    rintro rfl
    exact neq (val (graph ((hc _).mp t.2.1)) (cut _ yd)).2
  exact ⟨_,_,hx,hy,g,ne⟩

end IU611.Hjorth

import IU846Stopping

/-! The prefix of first crossings is an antichain. Its sections are internal
sets. The geometric cut estimate uses continuity along their internally
finite partial unions. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU842 (Coord D NN Mass)
namespace IU846.Machine
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K L n k e t x y s v r g a b J H i j : M} {z : d.ZF}

def stopSet (z : d.ZF) (J n t i a : M) :=
  spec a (fun x => E x d.C ∧ stopped z J n t x i)

theorem stopArray (z : d.ZF) (J n t : M) :
    ∃ F, IU842.fn F (IU842.N d.w) (IU842.allY d.C) ∧
      ∀ i a, ap F i a ↔ d.N i ∧ stopSet z J n t i a := by
  have : Nonempty M := ⟨d.z⟩
  have hd : IU842.D₂ (stopSet z J n t) := by
    unfold IU842.D₂ stopSet spec
    apply D.all
    apply D.iff
    · fm
    apply D.and
    · fm
    exact stopForm z J n t (Coord.arg _) (Coord.arg _)
  apply (zf842 z).assign d.w _ hd
  · intro i _
    have di : IU842.D₁ (fun x => stopped z J n t x i) :=
      stopForm z J n t (Coord.arg _) (Coord.par _)
    obtain ⟨B,eb⟩ := (zf842 z).sep d.C _ di
    exact ⟨B,eb,fun _ e => z.unique e eb⟩
  · exact fun _ _ _ e _ h => ((e _).mp h).1

theorem charge (h : d.Inputs K) (hl : d.fair L) (sj : d.shift J)
    (tc : E t d.C) (N I : NatI h.zf) (sa : stopSet h.zf J N.val t I.val a)
    {m : M} (c : Coupled d (IU842.allY d.C) L m)
    (lm : IU842.law d.z d.w (IU842.allY d.C) m) :
    IU842.mass (zf842 h.zf) m a ≤ grid h (N+I).next 1 := by
  have z := zf842 h.zf
  by_cases ne : ∃ x, E x a
  · obtain ⟨x,xa⟩ := ne
    obtain ⟨s,fs,all⟩ := oneCylinder h sj tc N I ((sa _).mp xa).2.1
    obtain ⟨B,v,bv,lv,ep⟩ := hl.2 _ s (N+I).next.nat fs
    have subAB : sub a B := by
      intro y ya
      obtain ⟨yc,r,_⟩ := (sa _).mp ya
      exact (bv _).mpr ⟨yc,all _ r⟩
    have eq := (matchExists h ep.1).unique (cutMassAt h c lm lv)
      (epsMatch h (N+I).next ep)
    exact (z.massMono lm subAB (fun _ e => ((bv _).mp e).1)).trans (Mass.ext eq).le
  · have eq := h.zf.ext a d.z fun y => iff_of_false (fun e => ne ⟨y,e⟩)
      (fun e => (h.zf.empty y).mp e)
    rw [eq,z.massZero lm]
    exact Mass.nn _

theorem verticalBudget (h : d.Inputs K) (hl : d.fair L) (sj : d.shift J)
    (nn : d.N n) (tc : E t d.C) :
    d.slot L n (fun x => ∃ i, d.N i ∧ reached h.zf J n t x i) := by
  have z := zf842 h.zf
  have D := z.fullField d.C
  obtain ⟨F,ff,ef⟩ := stopArray h.zf J n t
  obtain ⟨B,bc,ub⟩ := D.unions F ff
  obtain ⟨m,c⟩ := toCuts h (allNamed h.zf d.C) hl.1.1.1
  have lm := (c.law h D).mp hl.1.1
  let N : NatI h.zf := ⟨n,nn⟩
  have bound := geometricCut h lm ff N ub
    (fun i _ ia => charge h hl sj tc N i ((ef _ _).mp ia).2 c lm)
  obtain ⟨v,⟨_,lv⟩,_⟩ := hl.1.1.1.2 B bc
  obtain ⟨e,me,_⟩ := matchBack h (grid h N 1).ok
  refine ⟨v,e,⟨B,?_,lv⟩,epsGrid h N me,
    (matchOrder h (cutMassAt h c lm lv) me).mpr bound⟩
  intro x
  constructor
  · intro xb
    obtain ⟨i,A,ni,ia,xa⟩ := (ub _).mp xb
    exact ⟨bc x xb,i,ni,((((ef _ _).mp ia).2 x).mp xa).2.1⟩
  · rintro ⟨xc,i,ni,fin⟩
    obtain ⟨j,nj,stop⟩ := firstCrossing h.zf ni fin
    obtain ⟨A,ja⟩ := ff.val nj
    exact (ub x).mpr ⟨j,A,nj,ja,(((ef _ _).mp ja).2 x).mpr ⟨xc,stop⟩⟩

end IU846.Machine

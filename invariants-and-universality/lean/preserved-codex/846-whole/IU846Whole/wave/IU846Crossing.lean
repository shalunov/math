import IU846Tickets

/-! At depth n+q the normalized capital reaches 2^n precisely when
the prefix has a finite lower sum of at least 2^(-q). The inequality
is on the receiver's own cuts. No conversion to external reals. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU842 (NN Mass mass allY)
namespace IU846.Machine
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K L J m t x i s y : M}

def capitalCross (h : d.Inputs K) (m t x : M) (N : NatI h.zf) :=
  ∃ Q R : NatI h.zf, ∃ s A, fn (el (N+Q).val) (el d.b) s ∧ sub s x ∧
    reserve h.zf t s R.val A ∧ grid h Q 1 ≤ mass (zf842 h.zf) m A

theorem capitalIff (h : d.Inputs K) (hl : d.fair L)
    (c : Coupled d (allY d.C) L m) (lm : IU842.law d.z d.w (allY d.C) m)
    (sj : d.shift J) (xc : E x d.C) (N : NatI h.zf) :
    capitalCross h m t x N ↔ ∃ i, d.N i ∧ reached h.zf J N.val t x i := by
  constructor
  · rintro ⟨Q,R,v,A,fv,vx,a,rich⟩
    obtain ⟨j,jq,p⟩ := early h hl c lm Q R a rich
    let I : NatI h.zf := ⟨j,natSub h.zf Q.nat _ jq⟩
    have bound : (N+I).next ≤ N+Q := by
      rw [← NN.addNext]
      exact add_le_add le_rfl (NN.nextLe (show I < Q from jq))
    obtain ⟨s,fs,sx⟩ := wordPrefix h xc (N+I).next.nat
    exact ⟨j,I.nat,_,s,hasDepth h sj N I,fn842.mpr fs,sx,
      p.shorten (shortenWord h xc fs fv sx vx bound)⟩
  · rintro ⟨i,ni,k,s,len,fs,sx,p⟩
    let I : NatI h.zf := ⟨i,ni⟩
    obtain rfl := depth h sj N I len
    obtain ⟨A,a,_⟩ := reserveExists h.zf t s I.next.val
    obtain ⟨B,b,mb⟩ := ticketMeasure h hl c lm I
    refine ⟨I.next,I.next,s,A,?_,sx,a,?_⟩
    · rw [NN.addNext]
      exact fn842.mp fs
    · rw [← mb]
      apply (zf842 h.zf).massMono lm _ a.domain
      intro y yb
      obtain ⟨yc,tk⟩ := (b _).mp yb
      exact (a _).mpr ⟨yc,i,NN.nextGt I,tk,p⟩

theorem firstCylinder (h : d.Inputs K) (sj : d.shift J) (tc : E t d.C)
    (_xc : E x d.C) (N I : NatI h.zf) (stop : stopped h.zf J N.val t x I.val) :
    ∃ s, fn (el (N+I).next.val) (el d.b) s ∧ sub s x ∧
      ∀ y, E y d.C → (stopped h.zf J N.val t y I.val ↔ sub s y) := by
  obtain ⟨k,s,len,fs,sx,p⟩ := stop.1
  obtain rfl := depth h sj N I len
  have f := fn842.mp fs
  refine ⟨s,f,sx,fun y yc => ⟨?_,?_⟩⟩
  · rintro ⟨⟨k',v,len',fv,vy,pv⟩,_⟩
    obtain rfl := depth h sj N I len'
    exact subTrans (p.sub h tc pv f (fn842.mp fv) (subRefl _)) vy
  · intro sy
    refine ⟨⟨_,s,len,fs,sy,p⟩,?_⟩
    rintro j ji ⟨k',v,len',fv,vy,pv⟩
    let R : NatI h.zf := ⟨j,natSub h.zf I.nat _ ji⟩
    obtain rfl := depth h sj N R len'
    have bound : (N+R).next ≤ (N+I).next := by
      rw [← NN.addOne,← NN.addOne]
      exact add_le_add (add_le_add le_rfl (show R < I from ji).le) le_rfl
    have vs := shortenWord h yc (fn842.mp fv) f vy sy bound
    exact stop.2 j ji ⟨_,v,len',fv,subTrans vs sx,pv⟩

theorem capitalDetector (h : d.Inputs K) (hl : d.fair L) :
    ∃ T, d.test L T ∧ (∀ x, E x d.C → oracleRow d T x) ∧
      ∃ m, Coupled d (allY d.C) L m ∧ IU842.law d.z d.w (allY d.C) m ∧
        ∀ (N : NatI h.zf) a, ap T N.val a → ∀ t x, E x d.C →
          (Data.rect a x t ↔ capitalCross h m t x N) := by
  obtain ⟨T,test,hit,J,sj,e⟩ := oracleTest h hl
  obtain ⟨m,c⟩ := toCuts h (allNamed h.zf d.C) hl.1.1.1
  have lm := (c.law h ((zf842 h.zf).fullField d.C)).mp hl.1.1
  exact ⟨T,test,hit,m,c,lm,fun N a na t x xc =>
    (e _ a na t x).trans (capitalIff h hl c lm sj xc N).symm⟩

end IU846.Machine

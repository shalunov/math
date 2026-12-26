import IU844Encoder
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b D n i m N r t u v j a : M}
set_option maxHeartbeats 20000000
set_option maxRecDepth 6200

theorem FO.sameOff (w D n : M) : Internal₃ (SameOff w D n) := by
  intro α i x y hi hx hy
  unfold SameOff
  repeat' first | apply FO.pairCode | in_step

theorem Block.get (h : Block w D n m b r u) (zf : ZF M) (hw : Omega w)
    (hd : DoubleRun w D) (hn : n ∈ᵐ w) (hm : m ∈ᵐ w) (gr : Graph r w)
    (hi : i ∈ᵐ m) (code : PairCode w D n i j) : App r j a ↔ App u i a := by
  obtain ⟨x,ix⟩ := h.1.1.total hi
  obtain ⟨l,cl,lx⟩ := h.2 i x ix
  obtain rfl := (hd.pairTotal zf hw hn (zf.natSub hw hm i hi)).unique code cl
  exact ⟨fun p => gr.unique lx p ▸ ix,fun p => h.1.1.unique ix p ▸ lx⟩

theorem Block.localEq (p : Block w D n m b r u) (q : Block w D n m b t v)
    (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D) (hn : n ∈ᵐ w) (hm : m ∈ᵐ w)
    (gt : Graph t w) (ran : InRange w D n m N) (eq : PrefixEq r t N) : u = v := by
  have h : Block w D n m b t u := by
    refine ⟨p.1,?_⟩
    intro i a app
    obtain ⟨j,cj,aj⟩ := p.2 i a app
    exact ⟨j,cj,(eq j (ran i j (p.1.1.domain app) cj) a).1 aj⟩
  exact h.single q zf hw hd hn hm gt

theorem Block.glue (p : Block w D n m b r u) (q : Block w D n m b t u)
    (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D) (hn : n ∈ᵐ w) (hm : m ∈ᵐ w)
    (gr : Graph r w) (gt : Graph t w) (nw : N ∈ᵐ w)
    {x y : M} (hr : SameOff w D n m x r) (ht : SameOff w D n m y t)
    (eq : PrefixEq x y N) : PrefixEq r t N := by
  intro j hj a
  by_cases h : ∃ i, i ∈ᵐ m ∧ PairCode w D n i j
  · obtain ⟨i,im,code⟩ := h
    exact (p.get zf hw hd hn hm gr im code).trans (q.get zf hw hd hn hm gt im code).symm
  · have jw := zf.natSub hw nw j hj
    exact (hr j jw h a).symm.trans ((eq j hj a).trans (ht j jw h a))

theorem SameOff.symm (p : SameOff w D n m r t) : SameOff w D n m t r :=
  fun j hj h a => (p j hj h a).symm

theorem DoubleRun.patch (hd : DoubleRun w D) (zf : ZF M) (hw : Omega w)
    (hn : n ∈ᵐ w) (hm : m ∈ᵐ w) (mr : Maps r w b) (mv : Maps v m b) :
    ∃ t, Maps t w b ∧ SameOff w D n m r t ∧ Block w D n m b t v := by
  let R := fun j a =>
    (∃ i, i ∈ᵐ m ∧ PairCode w D n i j ∧ App v i a) ∨
    ((¬ ∃ i, i ∈ᵐ m ∧ PairCode w D n i j) ∧ App r j a)
  have dr : Internal₂ R := by
    intro α x y hx hy
    unfold R
    repeat' first | apply FO.pairCode | in_step
  have tot : ∀ j, j ∈ᵐ w → ∃! a, R j a := by
    intro j jw
    by_cases h : ∃ i, i ∈ᵐ m ∧ PairCode w D n i j
    · obtain ⟨i,im,ci⟩ := h
      obtain ⟨a,ia⟩ := mv.1.total im
      refine ⟨a,.inl ⟨i,im,ci,ia⟩,?_⟩
      rintro x (⟨l,lm,cl,lx⟩|⟨no,_⟩)
      · obtain rfl := (ci.injective cl zf hw hd (zf.natSub hw hm _ im)
          (zf.natSub hw hm _ lm)).2
        exact mv.1.unique lx ia
      · exact absurd ⟨i,im,ci⟩ no
    · obtain ⟨a,ja⟩ := mr.1.total jw
      refine ⟨a,.inr ⟨h,ja⟩,?_⟩
      rintro x (⟨l,lm,cl,_⟩|⟨_,jx⟩)
      · exact absurd ⟨l,lm,cl⟩ h
      · exact mr.1.unique jx ja
  obtain ⟨t,gt,rep⟩ := zf.graphOf _ w dr tot
  refine ⟨t,⟨gt,?_⟩,?_,mv,?_⟩
  · intro j a jw ja
    rcases ((rep j a).1 ja).2 with ⟨i,im,_,ia⟩|⟨_,app⟩
    · exact mv.2 i a im ia
    · exact mr.2 j a jw app
  · intro j jw no a
    refine ⟨fun app => (rep j a).2 ⟨jw,.inr ⟨no,app⟩⟩,?_⟩
    intro ja
    rcases ((rep j a).1 ja).2 with ⟨i,im,ci,_⟩|⟨_,app⟩
    · exact absurd ⟨i,im,ci⟩ no
    · exact app
  · intro i a ia
    have im := mv.1.domain ia
    obtain ⟨j,cj,_⟩ := hd.pairTotal zf hw hn (zf.natSub hw hm i im)
    exact ⟨j,cj,(rep j a).2 ⟨cj.value,.inl ⟨i,im,cj,ia⟩⟩⟩

end IU844

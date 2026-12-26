import ICNat

/-! Choice of real codes is derived within the membership structure. The
second strategy is applied to an internally constant sequence for each index. -/
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {C t i j n T f g : V}
def bits (z x c : V) := ∀ i, e i c ↔ ∃ b, G x i b ∧ b ≠ z

def turn (w t y i b : V) := ∃ a, seq w i a ∧ sub a y ∧ G t a b

def responds (w t x y : V) :=
  ∀ i, N w i → ∃ j b, succ i j ∧ turn w t x j b ∧ G y i b

def constantSeq (w i x : V) := ∀ j, N w j → G x j i

namespace ZF
variable (h : ZF z w)
include h

theorem turnUnique (ht : fn t (hist w) (N w)) (py : play w y) (ni : N w i) :
    ∃! b, N w b ∧ turn w t y i b := by
  obtain ⟨a,⟨pa,sa⟩,u⟩ := h.restrictSeq y py ni
  have aa : hist w a := ⟨i,ni,pa⟩
  obtain ⟨b,hb⟩ := ht.val aa
  refine ⟨b,⟨(ht.typed hb).2,a,pa,sa,hb⟩,?_⟩
  rintro b' ⟨_,a',pa',sa',hb'⟩
  rw [u a' ⟨pa',sa'⟩] at hb'
  exact ht.unique hb' hb aa

theorem secondExists (ht : fn t (hist w) (N w)) (px : play w x) :
    ∃! y, play w y ∧ responds w t x y := by
  have : Nonempty V := ⟨z⟩
  let P := fun i b => ∃ j, succ i j ∧ turn w t x j b
  have r (i : V) (ni : N w i) : ∃! b, N w b ∧ P i b := by
    obtain ⟨j,nj,s⟩ := h.next ni
    obtain ⟨b,⟨nb,bh⟩,u⟩ := h.turnUnique ht px nj
    refine ⟨b,⟨nb,j,s,bh⟩,?_⟩
    rintro b' ⟨nb',j',s',t'⟩
    rw [h.uniqueSucc s' s] at t'
    exact u b' ⟨nb',t'⟩
  obtain ⟨y,py,spec⟩ := h.graph w w P (by fm) r
  refine ⟨y,⟨py,?_⟩,?_⟩
  · intro i ni
    obtain ⟨b,hb⟩ := py.val ni
    obtain ⟨j,s,u⟩ := ((spec _ _).mp hb).2.2
    exact ⟨j,b,s,u,hb⟩
  · rintro y' ⟨py',hy'⟩
    apply h.fnExt py' py
    intro i b ib
    obtain ⟨ni,nb⟩ := fn.typed py' ib
    obtain ⟨j,b',s,m,q⟩ := hy' i ni
    rw [fn.unique py' q ib ni] at m
    exact (spec _ _).mpr ⟨ni,nb,j,s,m⟩

theorem constExists (ni : N w i) : ∃! x, play w x ∧ constantSeq w i x := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨x,px,spec⟩ := h.graph w w (fun _ b => b = i) (by fm)
    (fun _ _ => ⟨i,⟨ni,rfl⟩,fun _ v => v.2⟩)
  refine ⟨x,⟨px,fun j nj => (spec _ _).mpr ⟨nj,ni,rfl⟩⟩,?_⟩
  rintro y ⟨py,cy⟩
  apply h.fnExt py px
  intro j b jb
  obtain ⟨nj,nb⟩ := fn.typed py jb
  exact (spec _ _).mpr ⟨nj,nb,fn.unique py jb (cy _ nj) nj⟩

theorem bitsUnique (p : bits z x a) (q : bits z x b) : a = b :=
  h.ext fun j => (p j).trans (q j).symm

theorem encodeBits (subc : sub c w) : ∃ y, play w y ∧ bits z y c := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨u,nu,s⟩ := h.next h.zero
  have nz : u ≠ z := h.neZero ((s _).mpr (.inr rfl))
  obtain ⟨y,py,p⟩ := h.graph w w
    (fun j b => (e j c ∧ b = u) ∨ (¬ e j c ∧ b = z)) (by fm) (by
      intro j _
      by_cases jc : e j c
      · exact ⟨u,⟨nu,.inl ⟨jc,rfl⟩⟩,fun _ hb => (hb.2.resolve_right (fun a => a.1 jc)).2⟩
      · exact ⟨z,⟨h.zero,.inr ⟨jc,rfl⟩⟩,fun _ hb => (hb.2.resolve_left (fun a => jc a.1)).2⟩)
  refine ⟨y,py,fun j => ⟨fun jc => ⟨u,(p j u).mpr ⟨subc _ jc,nu,.inl ⟨jc,rfl⟩⟩,nz⟩,?_⟩⟩
  rintro ⟨b,hb,ne⟩
  exact (((p _ _).mp hb).2.2.resolve_right (fun x => ne x.2)).1

theorem emptySeq (y : V) : seq w z z ∧ sub z y := by
  exact ⟨⟨fun p hp => (h.empty p hp).elim,fun i hi => (h.empty i hi).elim⟩,
    fun a ha => (h.empty a ha).elim⟩

/-- Every total internal family of nonempty sets of Cantor reals has
an internal selecting function. There is no external sequence premise. -/
theorem choiceReal (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (T : V) (total : ∀ i, N w i → ∃ c, e c C ∧ G T i c) :
    ∃ f, fn f (N w) (fun c => e c C) ∧ ∀ i c, G f i c → G T i c := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨B,hB⟩ := h.seqSet
  let win := fun x y => ∃ i c, G x z i ∧ bits z y c ∧ e c C ∧ G T i c
  obtain ⟨A,a,spec⟩ := h.relSet B B (fun x y => ¬ win x y) (by fm)
  have r : rel A (play w) (play w) := by
    intro p hp
    obtain ⟨x,y,px,py,o⟩ := a p hp
    exact ⟨x,y,(hB x).mp px,(hB y).mp py,o⟩
  rcases ad A r with ⟨t,tg,hw⟩ | ⟨t,tg,hw⟩
  · obtain ⟨i,ti⟩ := tg.val (x := z) ⟨z,h.zero,(h.emptySeq z).1⟩
    obtain ⟨c,hc,hT⟩ := total i (tg.typed ti).2
    obtain ⟨y,py,bc⟩ := h.encodeBits ((cantor c).mp hc)
    obtain ⟨x,px,ps⟩ := h.graph w w (turn w t y) (by fm) (fun _ nj => h.turnUnique tg py nj)
    have xz : G x z i := (ps _ _).mpr ⟨h.zero,(tg.typed ti).2,z,
      (h.emptySeq y).1,(h.emptySeq y).2,ti⟩
    have hA := hw x y px py (by
      intro j nj
      obtain ⟨b,jb⟩ := px.val nj
      obtain ⟨a,pa,sa,ab⟩ := ((ps _ _).mp jb).2.2
      exact ⟨a,b,pa,sa,ab,jb⟩)
    exact (((spec _ _).mp hA).2.2 ⟨i,c,xz,bc,hc,hT⟩).elim
  · let F := fun i c => ∃ x y, play w x ∧ constantSeq w i x ∧ play w y ∧
        responds w t x y ∧ bits z y c ∧ G T i c
    have ok (i : V) (ni : N w i) : ∃! c, e c C ∧ F i c := by
      obtain ⟨x,⟨px,cx⟩,ux⟩ := h.constExists ni
      obtain ⟨y,⟨py,ry⟩,uy⟩ := h.secondExists tg px
      have wxy : win x y := by
        by_contra bad
        refine hw x y px py ?_ ((spec _ _).mpr ⟨(hB x).mpr px,(hB y).mpr py,bad⟩)
        intro j nj
        obtain ⟨k,b,s,⟨a,pa,sa,ta⟩,jb⟩ := ry j nj
        exact ⟨k,a,b,s,pa,sa,ta,jb⟩
      obtain ⟨i',c,xi,bc,cc,hT⟩ := wxy
      rw [fn.unique px xi (cx z h.zero) h.zero] at hT
      refine ⟨c,⟨cc,x,y,px,cx,py,ry,bc,hT⟩,?_⟩
      rintro d ⟨_,x',y',px',cx',py',ry',bd,_⟩
      rw [ux _ ⟨px',cx'⟩] at ry'
      rw [uy _ ⟨py',ry'⟩] at bd
      exact h.bitsUnique bd bc
    obtain ⟨f,hf,pf⟩ := h.graph w C F (by fm) ok
    refine ⟨f,hf,fun i c ic => ?_⟩
    obtain ⟨_,_,_,_,_,_,_,pt⟩ := ((pf _ _).mp ic).2.2
    exact pt
end ZF
end IU842

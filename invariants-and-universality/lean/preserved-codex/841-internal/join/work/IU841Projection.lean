import IU841Subsequence
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

variable {P f g m r L : M}
open IU842 (allY)


structure Coordinate (h : d.ZF) (p : M) (F : NatI h → NatI h) : Prop where
  fn' : fn (el d.C) (el d.C) p
  inj : Function.Injective F
  small : ∀ i n : NatI h, i < n → F i < n+n
  read : ∀ x y, ap p x y → ∀ i : NatI h, ap y i.val d.o ↔ ap x (F i).val d.o

theorem coordinateIndex (h : d.ZF) {p t : M} (eo : d.evenOdd p t)
    (r : M) (sel : r = p ∨ r = t) : ∃ F, Coordinate h r F := by
  have lt {i j : NatI h} (ij : i < j) : i+i < j+j := add_lt_add ij ij
  rcases sel with rfl|rfl
  · refine ⟨fun i => i+i,eo.1,?_,fun _ _ e => lt e,?_⟩
    · intro i j e
      exact le_antisymm (le_of_not_gt fun l => (lt l).ne e.symm)
        (le_of_not_gt fun l => (lt l).ne e)
    · intro x y xy i
      obtain ⟨v,⟨_,xv⟩,_⟩ := eo.2.1.2 x (apTyped eo.1.1 xy).1
      exact (eo.2.2 x y v xy xv _ _ _ (addVal h i i) (i+i).step _).1
  · refine ⟨fun i => (i+i).next,eo.2.1,?_,?_,?_⟩
    · intro i j e
      have eq : i+i = j+j := add_right_cancel (b := 1) (by rw [NN.addOne,NN.addOne]; exact e)
      exact le_antisymm (le_of_not_gt fun l => (lt l).ne eq.symm)
        (le_of_not_gt fun l => (lt l).ne eq)
    · intro i n e
      rw [← NN.addOne,add_assoc,NN.addOne]
      exact add_lt_add_of_lt_of_le e (NN.nextLe e)
    · intro x y xy i
      obtain ⟨u,⟨_,xu⟩,_⟩ := eo.1.2 x (apTyped eo.2.1.1 xy).1
      exact (eo.2.2 x u y xu xy _ _ _ (addVal h i i) (i+i).step _).2

theorem onSubsets (h : d.Inputs K) (c : Chart d P f g) {p : M}
    {F : NatI h.zf → NatI h.zf} (coord : Coordinate h.zf p F) :
    ∃ r, fn (el P) (el P) r ∧ projects h.zf r F ∧
      ∀ x y a b, ap p x y → ap f x a → ap f y b → ap r a b := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  let R (a b : M) := ∃ x y, IU842.G g a x ∧ IU842.G p x y ∧ IU842.G f y b
  obtain ⟨r,fr,er⟩ := z.assign P R (by fm) (el P) (by
    intro a ap'
    obtain ⟨x,⟨xc,ax⟩,_⟩ := c.toGraph.2 a ap'
    obtain ⟨y,⟨yc,xy⟩,_⟩ := coord.fn'.2 x xc
    obtain ⟨b,⟨_,yb⟩,_⟩ := c.toSubset.2 y yc
    refine ⟨b,⟨x,y,ax,xy,yb⟩,?_⟩
    rintro t ⟨u,v,au,uv,vt⟩
    obtain rfl := apUnique c.toGraph ax au
    obtain rfl := apUnique coord.fn' xy uv
    exact apUnique c.toSubset vt yb) (by
      rintro a b _ ⟨_,_,_,_,yb⟩
      exact (apTyped c.toSubset.1 yb).2)
  refine ⟨r,fn842.mp fr,?_,?_⟩
  · intro a b ab i
    obtain ⟨_,x,y,ax,xy,yb⟩ := (er _ _).mp ab
    exact (((c.forward _ _).mp yb).2.2 _ i.nat).symm.trans
      ((coord.read _ _ xy i).trans (((c.reverse _ _).mp ax).2.2 _ (F i).nat))
  · intro x y a b xy xa yb
    exact (er _ _).mpr ⟨(apTyped c.toSubset.1 xa).2,x,y,
      (c.reverse _ _).mpr ((c.forward _ _).mp xa),xy,yb⟩

theorem projectMass (h : d.Inputs K) (hl : d.fair L) {p : M}
    {F : NatI h.zf → NatI h.zf} (coord : Coordinate h.zf p F) {a u : M} (ac : sub a d.C)
    (iv : IU842.inverseImage p a u) (v : M) (av : ap L a v) : ap L u v := by
  have z := zf842 h.zf
  obtain ⟨P,f,g,c⟩ := chart h
  obtain ⟨r,fr,pr,rr⟩ := onSubsets h c coord
  obtain ⟨t,cl⟩ := toCuts h (allNamed h.zf d.C) hl.1.1.1
  have lt := (cl.law h (z.fullField d.C)).mp hl.1.1
  obtain ⟨m,lm,tr⟩ := push h.zf lt c.toSubset
  have inv := subInvariant h c.space lm (fairMass h hl c cl tr lm) fr F coord.inj pr
  obtain ⟨A,iA⟩ := z.inverseExists (fn842.mpr c.toGraph) a
  have fg : ∀ x y, ap g x y ↔ ap f y x :=
    fun _ _ => (c.reverse _ _).trans (c.forward _ _).symm
  have ia := invOther c.toGraph c.toSubset fg ac iA
  obtain ⟨B,iB⟩ := z.inverseExists (fn842.mpr fr) A
  have iu : IU842.inverseImage f B u := by
    intro x
    constructor
    · intro xu
      obtain ⟨y,xy,ya⟩ := (iv _).mp xu
      obtain ⟨b,⟨_,xb⟩,_⟩ := c.toSubset.2 _ (apTyped coord.fn'.1 xy).1
      obtain ⟨e,ye,eA⟩ := (ia _).mp ya
      exact ⟨b,xb,(iB _).mpr ⟨e,rr _ _ _ _ xy xb ye,eA⟩⟩
    · rintro ⟨b,xb,bB⟩
      obtain ⟨y,⟨yc,xy⟩,_⟩ := coord.fn'.2 _ (apTyped c.toSubset.1 xb).1
      obtain ⟨e,⟨_,ye⟩,_⟩ := c.toSubset.2 _ yc
      exact (iv _).mpr ⟨y,xy,(ia _).mpr ⟨e,ye,(invMem fr iB (rr _ _ _ _ xy xb ye)).mp bB⟩⟩
  obtain ⟨s,as'⟩ := lt.1.val ac
  have As := (tr _ _ _ (invInside c.toGraph iA) ia).mpr as'
  have Bs := (inv _ _ _ (invInside c.toGraph iA) iB).mp As
  exact cl.backward h ((tr _ _ _ (invInside fr iB) iu).mp Bs) (cl.matchAt av as')
end
end IU841.Link

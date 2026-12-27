import IU611Prune

/-! Collapse the actually used alphabet, an arbitrary subset of an
ordinal, to its ordinal order type. The resulting ordinal is a real
image without any regularity assumption on Θ. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}
variable [z : ZF M] {a b c d e f g i j x y t : M.obj}
variable {E : Context M α} {p q v w h k s : M.obj}
variable {l n u r : M.obj}

def Alphabet (M : Sets.{u}) (t d b : M.obj) := M.sub b d ∧
  ∀ s, M.mem s t → ∀ i x, M.atPair s i x → M.mem x b

theorem support (hc : Cantor M c) (tree : SyntaxTree M d t l f n) (sm : RealImage M c t) :
    ∃ b, Alphabet M t d b ∧ RealImage M c b := by
  obtain ⟨b,hb⟩ := separate d (P:=fun x => ∃ s i, M.mem s t ∧ M.atPair s i x) (by fo)
  obtain ⟨p,hp⟩ := productExists t M.omega
  let R := fun q x => ∃ s i, M.mem s t ∧ q = M.ordered s i ∧ M.atPair s i x
  have dr : DefRel M R := by apply D.binary;unfold R;fo
  refine ⟨b,⟨fun _ k => ((hb _).mp k).1,?_⟩,?_⟩
  · intro s hs i x h
    obtain ⟨_,_,m⟩ := tree.2.2.1 _ hs
    obtain ⟨hi,rfl⟩ := val (graph m) h
    exact (hb _).mpr ⟨(m.2 _ hi).1,_,_,hs,h⟩
  apply partialRange dr (sm.product ((omegaSmall M).real hc) hc hp)
  · intro y hy
    obtain ⟨_,s,i,hs,h⟩ := (hb _).mp hy
    obtain ⟨_,hn,m⟩ := tree.2.2.1 _ hs
    have hi := omegaTrans M _ hn _ (val (graph m) h).1
    exact ⟨_,(hp _).mpr ⟨_,_,hs,hi,rfl⟩,_,_,hs,rfl,h⟩
  rintro q _ x y _ _ ⟨s,i,hs,rfl,k⟩ ⟨v,j,_,eq,m⟩
  obtain ⟨rfl,rfl⟩ := orderedEq.mp eq
  obtain ⟨_,_,ms⟩ := tree.2.2.1 _ hs
  exact (val (graph ms) k).2.trans (val (graph ms) m).2.symm

theorem rankSubset (od : M.Ordinal d) (sub : M.sub b d) :
    ∃ a g, M.Ordinal a ∧ M.Map g b a ∧ M.InjOn g b ∧ M.Onto g b a := by
  obtain ⟨r,_,lt⟩ := binarySet b (P:=M.mem) (by apply D.binary;fo)
  have wf : WF M b r := by
    intro u k ne
    obtain ⟨x,hx,low⟩ := z.foundation _ ne
    exact ⟨_,hx,fun y hy e => low _ ((lt _ _ (k _ hy) (k _ hx)).mp e) hy⟩
  obtain ⟨g,hg⟩ := foldExists wf
  obtain ⟨a,ha⟩ := rangeExists hg.1
  have eq (x) (hx : M.mem x b) (y) :
      M.mem y (M.app g x) ↔ ∃ i, M.mem i b ∧ M.mem i x ∧ y = M.app g i := by
    rw [hg.step hx]
    exact exists_congr fun i => and_congr_right fun hi => and_congr (lt _ _ hi hx) Iff.rfl
  have mg : M.Map g b a := ⟨hg.1.1,fun x hx =>
    ⟨(ha _).mpr ⟨_,hx,hg.1.2 x hx⟩,hg.1.2 _ hx⟩⟩
  have onto : M.Onto g b a := by
    intro y hy
    obtain ⟨i,hi,h⟩ := (ha _).mp hy
    exact ⟨_,hi,(val hg.1 h).2.symm⟩
  have inc (i j) (hi : M.mem i b) (hj : M.mem j b) (l : M.mem i j) :
      M.mem (M.app g i) (M.app g j) := (eq _ hj _).mpr ⟨_,hi,l,rfl⟩
  refine ⟨_,_,⟨hg.trans ha,?_,?_⟩,mg,?_,onto⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := onto _ hx
    intro y hy z hz
    obtain ⟨j,hj,ji,rfl⟩ := (eq _ hi _).mp hy
    obtain ⟨k,hk,kj,rfl⟩ := (eq _ hj _).mp hz
    exact inc _ _ hk hi (od.2.1 _ (sub _ hi) _ ji _ kj)
  · intro x y hx hy
    obtain ⟨i,hi,rfl⟩ := onto _ hx
    obtain ⟨j,hj,rfl⟩ := onto _ hy
    exact (od.2.2 _ _ (sub _ hi) (sub _ hj)).imp (congrArg (M.app g))
      (Or.imp (inc _ _ hi hj) (inc _ _ hj hi))
  intro i j hi hj e
  refine (od.2.2 _ _ (sub _ hi) (sub _ hj)).resolve_right ?_
  rintro (l|l)
  · have m := inc _ _ hi hj l;rw [e] at m;exact irreflexive _ m
  have m := inc _ _ hj hi l;rw [e] at m;exact irreflexive _ m

theorem RealImage.forward (sm : RealImage M c b) (h : M.Map g b a) (o : M.Onto g b a) :
    RealImage M c a := by
  obtain ⟨_,_,le,m,k⟩ := sm
  obtain ⟨_,hp,eq⟩ := compose m h
  refine ⟨_,_,le,hp,fun x hx => ?_⟩
  obtain ⟨i,hi,rfl⟩ := o x hx
  obtain ⟨j,hj,rfl⟩ := k _ hi
  exact ⟨_,hj,eq _ hj⟩

end IU611.L

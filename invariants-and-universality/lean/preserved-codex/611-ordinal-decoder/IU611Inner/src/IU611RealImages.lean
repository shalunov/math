import IU611BinaryCodes

/-! True preimages. A real-coded surjection has a domain which is a
subset of the reals. Nonempty targets also have a total surjection. -/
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

def RealImage (M : Sets.{u}) (c b : M.obj) :=
  ∃ d f, M.AtMost d c ∧ M.Map f d b ∧ M.Onto f d b

def AllHC (M : Sets.{u}) (b : M.obj) := ∀ x, M.mem x b ↔ HC M x

theorem allHCExists (hc : Cantor M c) : ∃ b, AllHC M b ∧ RealImage M c b := by
  obtain ⟨u,hu,h⟩ := codeDomain M
  obtain ⟨d,hd⟩ := separate u (P:=fun x => ∃ y, Reads M x y)
    (by repeat' first | apply D.reads | foStep)
  have tot (x) (hx : M.mem x d) : ∃ y, Reads M x y ∧ ∀ t, Reads M x t → t = y := by
    obtain ⟨y,hy⟩ := ((hd _).mp hx).2
    exact ⟨_,hy,fun _ k => readsUnique k hy⟩
  obtain ⟨f,hf,k⟩ := buildGraph d (R:=Reads M) (D.reads (there root) here) tot
  obtain ⟨b,hb⟩ := rangeExists hf
  have m : M.Map f d b := ⟨hf.1, fun i hi =>
    ⟨(hb _).mpr ⟨_,hi,hf.2 _ hi⟩,hf.2 _ hi⟩⟩
  have o : M.Onto f d b := by
    intro y hy
    obtain ⟨i,hi,e⟩ := (hb _).mp hy
    exact ⟨_,hi,(val hf e).2.symm⟩
  have sub : M.sub d u := fun _ e => ((hd _).mp e).1
  refine ⟨b,fun x => ⟨?_,?_⟩,_,_,atMostTrans (subsetInj sub)
    (atMostTrans hu (powerToCantor hc)),m,o⟩
  · intro hx
    obtain ⟨i,hi,rfl⟩ := o _ hx
    exact readsHC (k _ hi)
  intro hx
  obtain ⟨i,hi,e⟩ := h x hx
  have md := (hd _).mpr ⟨hi,_,e⟩
  rw [readsUnique e (k _ md)]
  exact (m.2 _ md).1

theorem RealImage.sub (h : RealImage M c b) (sub : M.sub a b) : RealImage M c a := by
  obtain ⟨d,f,le,hf,o⟩ := h
  obtain ⟨u,hu⟩ := separate d (P:=fun i => ∃ x, M.atPair f i x ∧ M.mem x a) (by fo)
  have ud : M.sub u d := fun _ k => ((hu _).mp k).1
  obtain ⟨g,hg,e⟩ := restrictFn (graph hf) ud
  refine ⟨u,g,atMostTrans (subsetInj ud) le,⟨hg.1,fun i hi => ⟨?_,hg.2 _ hi⟩⟩,?_⟩
  · obtain ⟨x,k,hx⟩ := ((hu _).mp hi).2
    rw [restricted (graph hf) hg e hi,←(val (graph hf) k).2]
    exact hx
  intro x hx
  obtain ⟨i,hi,rfl⟩ := o x (sub x hx)
  have m := (hu _).mpr ⟨hi,_,(hf.2 _ hi).2,hx⟩
  exact ⟨_,m,restricted (graph hf) hg e m⟩

theorem subHCRealImage (hc : Cantor M c) (h : SubHC M s) : RealImage M c s := by
  obtain ⟨_,hb,k⟩ := allHCExists hc
  exact k.sub (fun x hx => (hb x).mpr (h x hx))

theorem RealImage.total (h : RealImage M c b) (ne : b ≠ M.empty) :
    ∃ p, M.Map p c b ∧ M.Onto p c b := by
  obtain ⟨d,f,⟨g,hg,inj⟩,hf,o⟩ := h
  obtain ⟨w,hw,_⟩ := z.foundation _ ne
  let R := fun x y => (∃ i, M.atPair g i x ∧ M.atPair f i y) ∨ ((¬ ∃ i, M.atPair g i x) ∧ y = w)
  have dR : DefRel M R := by apply D.binary;unfold R;fo
  have ex (x) (_ : M.mem x c) : ∃ y, M.mem y b ∧ R x y := by
    by_cases hx : ∃ i, M.atPair g i x
    · obtain ⟨i,hi⟩ := hx
      have e := hf.2 i (val (graph hg) hi).1
      exact ⟨_,e.1,.inl ⟨_,hi,e.2⟩⟩
    exact ⟨_,hw,.inr ⟨hx,rfl⟩⟩
  have un (x) (_ : M.mem x c) (y t) (_ : M.mem y b) (_ : M.mem t b)
      (l : R x y) (m : R x t) : y = t := by
    rcases l with ⟨i,hi,u⟩|⟨h,rfl⟩ <;> rcases m with ⟨j,hj,v⟩|⟨k,rfl⟩
    · obtain ⟨di,ei⟩ := val (graph hg) hi
      obtain ⟨dj,ej⟩ := val (graph hg) hj
      rw [inj i j di dj (ei.symm.trans ej)] at u
      exact (val (graph hf) u).2.trans (val (graph hf) v).2.symm
    · exact (k ⟨_,hi⟩).elim
    · exact (h ⟨_,hj⟩).elim
    rfl
  obtain ⟨p,hp,k⟩ := makeGraph dR ex un
  refine ⟨_,hp,fun x hx => ?_⟩
  obtain ⟨i,hi,rfl⟩ := o _ hx
  have e := hg.2 i hi
  exact ⟨_,e.1,un _ e.1 _ _ (hp.2 _ e.1).1 hx (k _ e.1) (.inl ⟨_,e.2,(hf.2 _ hi).2⟩)⟩

theorem printedSurjection (hc : Cantor M c) (hs : SubHC M s) (ne : s ≠ M.empty) :
    ∃ p, M.Map p c s ∧ M.Onto p c s := (subHCRealImage hc hs).total ne

end IU611.L

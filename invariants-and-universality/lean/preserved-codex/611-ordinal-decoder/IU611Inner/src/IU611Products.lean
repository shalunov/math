import IU611Isomorphism

/-! Coding pairs and subsets by reals in ZF. Small means admitting
an internal injection into the full internal power set of ω. -/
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

def Product (M : Sets.{u}) (a b c : M.obj) :=
  ∀ t, M.mem t c ↔ ∃ x y, M.mem x a ∧ M.mem y b ∧ t = M.ordered x y

def Small (M : Sets.{u}) (b : M.obj) := M.AtMost b (M.power M.omega)

theorem productExists (a b : M.obj) : ∃ c, Product M a b c := by
  obtain ⟨c,hc⟩ := separate (rect M a b)
    (P:=fun t => ∃ x y, M.mem x a ∧ M.mem y b ∧ t = M.ordered x y) (by fo)
  refine ⟨_,fun t => (hc _).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨_,_,hx,hy,rfl⟩
  exact rectMem hx hy

theorem powersMono (h : M.AtMost a b) : M.AtMost (M.power a) (M.power b) := by
  obtain ⟨f,hf,inj⟩ := h
  let R := fun x v => ∀ y, M.mem y v ↔ M.mem y b ∧ ∃ i, M.mem i x ∧ M.atPair f i y
  have d : DefRel M R := by apply D.binary;unfold R;fo
  have ex (x) (_ : M.mem x (M.power a)) : ∃ v, M.mem v (M.power b) ∧ R x v := by
    obtain ⟨v,hv⟩ := separate b (P:=fun y => ∃ i, M.mem i x ∧ M.atPair f i y) (by fo)
    exact ⟨v,(z.power_spec ..).mpr (fun _ h => ((hv _).mp h).1),hv⟩
  obtain ⟨g,hg,k⟩ := makeGraph d ex (fun _ _ _ _ _ _ l m =>
    z.ext _ _ (fun i => (l i).trans (m i).symm))
  have hit (x) (hx : M.mem x (M.power a)) (i) (hi : M.mem i a) :
      M.mem (M.app f i) (M.app g x) ↔ M.mem i x := by
    rw [k x hx]
    constructor
    · rintro ⟨_,j,hj,h⟩
      rw [inj _ _ hi ((z.power_spec ..).mp hx _ hj) (val (graph hf) h).2]
      exact hj
    exact fun h => ⟨(hf.2 _ hi).1,i,h,(hf.2 _ hi).2⟩
  refine ⟨_,hg,fun x y hx hy eq => z.ext _ _ (fun i => ?_)⟩
  by_cases hi : M.mem i a
  · rw [←hit _ hx _ hi,←hit _ hy _ hi,eq]
  exact iff_of_false (fun h => hi ((z.power_spec ..).mp hx _ h))
    (fun h => hi ((z.power_spec ..).mp hy _ h))

theorem omegaSmall (M : Sets.{u}) [Z : ZF M] : Small M M.omega :=
  subsetInj (fun _ hi => (Z.power_spec ..).mpr (omegaTrans M _ hi))

theorem smallProduct (ha : Small M a) (hb : Small M b) (h : Product M a b c) : Small M c := by
  obtain ⟨f,hf,inj⟩ := ha
  obtain ⟨g,hg,jnj⟩ := hb
  obtain ⟨d,hd⟩ := productExists M.omega M.omega
  have count : M.AtMost d M.omega := countableSquare (subsetInj (subRefl _))
    (fun _ k => (hd _).mp k)
  let Tag := fun x y t => ∃ i j, M.mem i M.omega ∧ M.mem j M.omega ∧ t = M.ordered i j ∧
    ((i = M.empty ∧ ∃ u, M.atPair f x u ∧ M.mem j u) ∨
     (i = M.one ∧ ∃ v, M.atPair g y v ∧ M.mem j v))
  let R := fun t w => ∃ x y, M.mem x a ∧ M.mem y b ∧ t = M.ordered x y ∧
    ∀ z, M.mem z w ↔ M.mem z d ∧ Tag x y z
  have dt : DefRel M R := by apply D.binary;unfold R Tag;fo
  have ex (t) (ht : M.mem t c) : ∃ w, M.mem w (M.power d) ∧ R t w := by
    obtain ⟨x,y,hx,hy,rfl⟩ := (h _).mp ht
    obtain ⟨w,hw⟩ := separate d (P:=Tag x y) (by unfold Tag;fo)
    exact ⟨w,(z.power_spec ..).mpr (fun _ k => ((hw _).mp k).1),_,_,hx,hy,rfl,hw⟩
  have un (t) (_ : M.mem t c) (v w) (_ : M.mem v (M.power d)) (_ : M.mem w (M.power d))
      (l : R t v) (m : R t w) : v = w := by
    obtain ⟨x,y,_,_,rfl,k⟩ := l
    obtain ⟨i,j,_,_,e,p⟩ := m
    obtain ⟨rfl,rfl⟩ := orderedEq.mp e
    exact z.ext _ _ (fun i => (k i).trans (p i).symm)
  obtain ⟨p,hp,k⟩ := makeGraph dt ex un
  have tag (x y w) (hx : M.mem x a) (hy : M.mem y b)
      (r : ∀ z, M.mem z w ↔ M.mem z d ∧ Tag x y z) (i j) (hi : M.mem i M.omega) :
      M.atPair w i j ↔ (i = M.empty ∧ M.mem j (M.app f x)) ∨
        (i = M.one ∧ M.mem j (M.app g y)) := by
    rw [Sets.atPair,r]
    constructor
    · rintro ⟨_,l,m,_,_,eq,q⟩
      obtain ⟨rfl,rfl⟩ := orderedEq.mp eq
      rcases q with ⟨e,u,hu,hj⟩|⟨e,v,hv,hj⟩
      · rw [(val (graph hf) hu).2] at hj; exact .inl ⟨e,hj⟩
      rw [(val (graph hg) hv).2] at hj; exact .inr ⟨e,hj⟩
    rintro (⟨e,q⟩|⟨e,q⟩)
    · have hj := (z.power_spec ..).mp (hf.2 _ hx).1 _ q
      exact ⟨(hd _).mpr ⟨_,_,hi,hj,rfl⟩,_,_,hi,hj,rfl,.inl ⟨e,_,(hf.2 _ hx).2,q⟩⟩
    have hj := (z.power_spec ..).mp (hg.2 _ hy).1 _ q
    exact ⟨(hd _).mpr ⟨_,_,hi,hj,rfl⟩,_,_,hi,hj,rfl,.inr ⟨e,_,(hg.2 _ hy).2,q⟩⟩
  apply atMostTrans _ (powersMono count)
  refine ⟨_,hp,fun t u ht hu eq => ?_⟩
  obtain ⟨x,y,hx,hy,rfl,l⟩ := k _ ht
  obtain ⟨v,w,hv,hw,rfl,m⟩ := k _ hu
  rw [eq] at l
  have one : M.one ≠ M.empty := nonzero _
  apply orderedEq.mpr
  constructor
  · apply inj _ _ hx hv
    apply z.ext
    intro i
    have e := (tag _ _ _ hx hy l _ i z.infinity.1.1).symm.trans (tag _ _ _ hv hw m _ i z.infinity.1.1)
    simpa only [Ne.symm one, false_and, or_false, true_and,eq_self] using e
  apply jnj _ _ hy hw
  apply z.ext
  intro i
  have o : M.mem M.one M.omega := z.infinity.1.2 _ z.infinity.1.1
  have e := (tag _ _ _ hx hy l _ i o).symm.trans (tag _ _ _ hv hw m _ i o)
  simpa only [one,false_and,false_or,true_and,eq_self] using e

end IU611.L

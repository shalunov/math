import IU1712Index
/-! Internal recursion for the common sequence of gapped regular cardinals.
The comparison with F makes the sequence cofinal even when the object L
has no external regularity. The extra two successors are built in at every step. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 4500
noncomputable section
universe u
namespace IU1712.Pairing
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
open MixedBV.Ground.Relative.Native Signed Fusion
variable {M N D L F i V n x f y b : ZFSet.{u}}

def Room (M L i f b : ZFSet.{u}) :=
  ∀ j ∈ i, ∀ t ∈ L, pair j t ∈ f → ∃ s ∈ b, ∃ e ∈ b, Next M t s ∧ Next M s e

def Choose (M D L F i f n : ZFSet.{u}) :=
  D ∈ n ∧ Regular M n ∧ Relative.Infinite M n ∧
    (∀ x ∈ L, pair i x ∈ F → x ∈ n) ∧
    ∃ b ∈ n, ∃ c ∈ n, Initial M b ∧ Next M b c ∧ Room M L i f b

section
variable {A : Type (u+1)} {ctx : Env M A}
  {d l i f n b g : A → ZFSet.{u}} (W : Space M)
include W

def roomTest (hl : Slot ctx l) (hi : Slot ctx i) (hf : Slot ctx f) (hb : Slot ctx b) :
    Test ctx (fun w => Room M (l w) (i w) (f w) (b w)) :=
  Test.every W hi (Test.every W hl.up
    ((Test.edge W Slot.new.up Slot.new hf.up.up).imp
      (Test.someIn W hb.up.up (Test.someIn W hb.up.up.up
        ((Test.next W Slot.new.up.up Slot.new.up).and (Test.next W Slot.new.up Slot.new))))))

def chooseTest (hd : Slot ctx d) (hl : Slot ctx l) (hg : Slot ctx g)
    (hi : Slot ctx i) (hf : Slot ctx f) (hn : Slot ctx n) :
    Test ctx (fun w => Choose M (d w) (l w) (g w) (i w) (f w) (n w)) :=
  (Test.mem hd hn).and ((Test.regular W hn).and ((Test.Infinite W hn).and
    ((Test.every W hl ((Test.edge W hi.up Slot.new hg.up).imp (Test.mem Slot.new hn.up))).and
      (Test.someIn W hn (Test.someIn W hn.up ((Test.initial W Slot.new.up).and
        ((Test.next W Slot.new.up Slot.new).and
          (roomTest W hl.up.up hi.up.up hf.up.up Slot.new.up))))))))
end

theorem choose_defined (W : Space M) (dm : D ∈ M) (lm : L ∈ M) (fm : F ∈ M) :
    Defined M D L (Choose M D L F) := by
  intro X xm
  have v := (two lm fm).cons dm
  exact relation W (W.prod dm xm) lm v _
    (splitTest W Slot.new.up (fun w j g => Choose M D L F j g w.1)
      (chooseTest W (parameter v 0).up.up.up.up (parameter v 1).up.up.up.up
        (parameter v 2).up.up.up.up Slot.new.up Slot.new Slot.new.up.up))

theorem delta_lt (h : Hyp M D L) : D ∈ L := by
  obtain ⟨d,l,k⟩ := h.singular.2
  have o := h.singular.1.1.1
  rcases comparable h.cf.1 k.1 with s|s
  · by_cases e : D = d
    · exact e.symm ▸ l
    exact o.1 _ l _ (ord_cut h.cf.1 k.1 s e)
  by_cases e : d = D
  · exact e ▸ l
  exact (h.cf.2.2 _ (ord_cut k.1 h.cf.1 s e) k.2.1).elim

theorem prior (h : Hyp M D L) (hi : i ∈ D) (fm : f ∈ M) (fn : IsFunc i L f) :
    ∃ x ∈ L, ∀ j ∈ i, ∀ t ∈ L, pair j t ∈ f → t ∈ x := by
  by_contra! bad
  apply h.cf.2.2 _ hi
  refine ⟨_,fm,fn,?_⟩
  intro x xl
  obtain ⟨j,ji,t,tl,p,k⟩ := bad _ xl
  exact ⟨_,ji,_,tl,p,(h.singular.1.1.1.2.2 _ xl _ tl).elim Or.inr
    (fun w => .inl (w.resolve_right k))⟩

theorem full_scale (h : Hyp M D L) (co : Cofinal D L F)
    (seq : Governed D L V (Choose M D L F)) : Scale M D L V := by
  have o := h.singular.1.1.1
  refine ⟨⟨seq.1,?_,?_⟩,?_⟩
  · intro i hi n _ p
    have u := seq.2 _ hi _ p
    exact ⟨u.1,u.2.1⟩
  · intro x xl
    obtain ⟨i,hi,y,yl,e,k⟩ := co.2 _ xl
    obtain ⟨n,p,_⟩ := seq.1.2 _ hi
    have nl := (pair_mem_prod.mp (seq.1.1 p)).2
    have yn := (seq.2 _ hi _ p).2.2.2.1 _ yl e
    exact ⟨_,hi,_,nl,p,k.elim (fun a => a.symm ▸ yn) (fun a => o.2.1 _ nl _ yn _ a)⟩
  intro i hi n nl p
  obtain ⟨b,bn,c,cn,ib,bc,room⟩ := (seq.2 _ hi _ p).2.2.2.2
  have sub := o.2.1 _ nl _ bn
  constructor
  · intro j ji t tl e
    obtain ⟨s,sb,z,zb,k⟩ := room _ ji _ tl (part_pair.mpr ⟨e,ji,tl⟩)
    exact ⟨_,sub _ sb,_,sub _ zb,k⟩
  intro _
  refine ⟨_,bn,_,cn,ib,bc,?_⟩
  intro j ji t tl e
  obtain ⟨s,sb,z,zb,k,u⟩ := room _ ji _ tl (part_pair.mpr ⟨e,ji,tl⟩)
  exact ⟨_,sub _ sb,_,sub _ zb,k,u,.inr zb⟩

theorem scale_of_step (W : Space M) (h : Hyp M D L)
    (step : ∀ F ∈ M, Cofinal D L F → ∀ i ∈ D, ∀ f ∈ M, Governed i L f (Choose M D L F) →
      ∃ n ∈ L, Choose M D L F i f n) : ∃ V ∈ M, Scale M D L V := by
  obtain ⟨F,fm,co⟩ := h.cf.2.1
  obtain ⟨V,vm,v⟩ := recursive W h.index h.cf.1
    ⟨h.bound,L,h.bound,h.singular.1,identity_below W h.bound (fun _ p => p)⟩
    (choose_defined W h.index h.bound fm) (step F fm co)
  exact ⟨_,vm,full_scale h co v⟩

end IU1712.Pairing
end

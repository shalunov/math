import IU611Sequence

/-! The set of all internally finite histories over a real image λ is
a real image, including when the alphabet is empty. -/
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

def Words (M : Sets.{u}) (d u : M.obj) := ∀ s, M.mem s u ↔ Word M d s

theorem wordsExist (d : M.obj) : ∃ u, Words M d u := by
  obtain ⟨u,hu⟩ := separate (M.power (rect M M.omega d)) (P:=Word M d) (by unfold Word;fo)
  refine ⟨u,fun x => (hu _).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨n,hn,h⟩
  apply (z.power_spec ..).mpr
  intro t ht
  obtain ⟨i,hi,rfl⟩ := h.1 _ ht
  exact rectMem (omegaTrans M _ hn _ hi) (h.2 _ hi).1

theorem pad {n : M.obj} (hn : M.mem n M.omega) (hs : M.Map s n d) (hw : M.mem w d) :
    ∃ x, M.Map x M.omega d ∧ M.sub s x := by
  let R := fun i y => M.atPair s i y ∨ (¬ M.mem i n ∧ y = w)
  have dr : DefRel M R := by apply D.binary;unfold R;fo
  have ex (i) (_ : M.mem i M.omega) : ∃ y, M.mem y d ∧ R i y := by
    by_cases h : M.mem i n
    · exact ⟨_,(hs.2 _ h).1,.inl (hs.2 _ h).2⟩
    exact ⟨w,hw,.inr ⟨h,rfl⟩⟩
  have un (i) (_ : M.mem i M.omega) (x y) (_ : M.mem x d) (_ : M.mem y d)
      (l : R i x) (m : R i y) : x = y := by
    rcases l with e|⟨h,rfl⟩ <;> rcases m with p|⟨k,rfl⟩
    · exact (val (graph hs) e).2.trans (val (graph hs) p).2.symm
    · exact (k (val (graph hs) e).1).elim
    · exact (h (val (graph hs) p).1).elim
    rfl
  obtain ⟨x,hx,k⟩ := makeGraph dr ex un
  refine ⟨x,hx,fun t ht => ?_⟩
  obtain ⟨i,hi,rfl⟩ := hs.1 _ ht
  have m := omegaTrans M _ hn _ hi
  rw [←un _ m _ _ (hx.2 _ m).1 (hs.2 _ hi).1 (k _ m) (.inl (hs.2 _ hi).2)]
  exact (hx.2 _ m).2

variable {u : M.obj}

theorem wordsReal (hc : Cantor M c) (ad : AD M) (hd : RealImage M c d)
    (hu : Words M d u) : RealImage M c u := by
  by_cases ne : d = M.empty
  · have sub : M.sub u (M.power M.omega) := by
      intro x hx
      obtain ⟨_,_,k⟩ := (hu _).mp hx
      apply (z.power_spec ..).mpr
      intro t ht
      obtain ⟨i,hi,_⟩ := k.1 _ ht
      exact (z.empty_spec _ (ne ▸ (k.2 _ hi).1)).elim
    exact Small.real (subsetInj sub) hc
  obtain ⟨f,hf,o⟩ := hd.total ne
  obtain ⟨w,hw,_⟩ := z.foundation d ne
  obtain ⟨b,hb⟩ := powerMaps M.omega c
  obtain ⟨v,hv⟩ := productExists M.omega b
  have small := smallProduct (omegaSmall M) (sequencesSmall hc (fun _ h => (hb _).mp h)) hv
  let R := fun t s => ∃ n y, M.mem n M.omega ∧ M.mem y b ∧ t = M.ordered n y ∧ M.Map s n d ∧
    ∀ i, M.mem i n → ∃ j k, M.atPair y i j ∧ M.atPair f j k ∧ M.atPair s i k
  have dr : DefRel M R := by apply D.binary;unfold R;fo
  have ex (t) (ht : M.mem t v) : ∃ s, M.mem s u ∧ R t s := by
    obtain ⟨n,y,hn,hy,rfl⟩ := (hv _).mp ht
    have m := (hb _).mp hy
    obtain ⟨g,hg,eq⟩ := compose m hf
    obtain ⟨s,hs,sub⟩ := restrictFn (graph hg) (omegaTrans M _ hn)
    have sm : M.Map s n d := by
      refine ⟨hs.1,fun i hi => ⟨?_,hs.2 _ hi⟩⟩
      rw [restricted (graph hg) hs sub hi]
      exact (hg.2 _ (omegaTrans M _ hn _ hi)).1
    refine ⟨s,(hu _).mpr ⟨_,hn,sm⟩,_,_,hn,hy,rfl,sm,fun i hi => ?_⟩
    have hi' := omegaTrans M _ hn _ hi
    refine ⟨_,_,(m.2 _ hi').2,(hf.2 _ (m.2 _ hi').1).2,?_⟩
    rw [←eq _ hi',←restricted (graph hg) hs sub hi]
    exact hs.2 _ hi
  have un (t) (_ : M.mem t v) (s q) (_ : M.mem s u) (_ : M.mem q u)
      (l : R t s) (m : R t q) : s = q := by
    obtain ⟨n,y,_,hy,rfl,hs,k⟩ := l
    obtain ⟨n',y',_,_,e,hq,k'⟩ := m
    obtain ⟨rfl,rfl⟩ := orderedEq.mp e
    apply graphExt (graph hs) (graph hq)
    intro i hi
    obtain ⟨j,b,p,r,u⟩ := k _ hi
    obtain ⟨j',b',p',r',u'⟩ := k' _ hi
    have g := graph ((hb _).mp hy)
    rw [(val g p).2] at r;rw [(val g p').2] at r'
    exact (val (graph hs) u).2.symm.trans (((val (graph hf) r).2.trans
      (val (graph hf) r').2.symm).trans (val (graph hq) u').2)
  obtain ⟨p,hp,k⟩ := makeGraph dr ex un
  refine ⟨_,_,atMostTrans small (powerToCantor hc),hp,fun s hs => ?_⟩
  obtain ⟨n,hn,m⟩ := (hu _).mp hs
  obtain ⟨x,hx,sub⟩ := pad hn m hw
  obtain ⟨y,hy,eq⟩ := liftSequence hc ad hf o hx
  have h := (hb _).mpr hy
  have ht := (hv _).mpr ⟨_,_,hn,h,rfl⟩
  refine ⟨_,ht,un _ ht _ _ (hp.2 _ ht).1 hs (k _ ht) ⟨_,_,hn,h,rfl,m,fun i hi => ?_⟩⟩
  have hi' := omegaTrans M _ hn _ hi
  refine ⟨_,_,(hy.2 _ hi').2,(hf.2 _ (hy.2 _ hi').1).2,?_⟩
  rw [eq _ hi',←restricted (graph hx) (graph m) sub hi]
  exact (m.2 _ hi).2

end IU611.L

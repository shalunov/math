import IU841Grids

open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

theorem twoNext (h : d.ZF) (i : NatI h) : i.next + i.next = (i+i).next.next := by
  rw [NN.addNext,NN.nextAdd]

theorem lowMono (h : d.Inputs K) (hx : d.num x) :
    Monotone (low h hx.1) := by
  intro i j ij
  refine trackedTail h.zf (trackedLow h hx.1) i ?_ j ij
  intro l _
  unfold low
  rw [← gridStep h l,gridLe]
  rcases stepBits h hx l with e|e
  · exact e.ge
  · rw [e]
    exact (NN.nextGt _).le

theorem highAnti (h : d.Inputs K) (hx : d.num x) :
    Antitone (high h hx.1) := by
  intro i j ij
  refine trackedAnti h.zf (trackedHigh h hx.1) ?_ i j ij
  intro l
  unfold high
  rw [← gridStep h l,gridLe,twoNext]
  rcases stepBits h hx l with e|e
  · rw [e]
    exact (NN.nextGt _).le
  · rw [e]

theorem highStrict (h : d.Inputs K) (hx : fn d.N d.N x) (i : NatI h.zf)
    (t : d.dbl x i.val) : high h hx i.next < high h hx i := by
  unfold high
  rw [← gridStep h i,gridLt,twoNext,(roundStep h hx i).mp t]
  exact NN.nextGt _

theorem lowHigh (h : d.Inputs K) (hx : d.num x) (i j : NatI h.zf) :
    low h hx.1 i < high h hx.1 j := by
  have t (l : NatI h.zf) : low h hx.1 l < high h hx.1 l :=
    (gridLt h l _ _).mpr (NN.nextGt _)
  rcases le_total i j with e|e
  · exact lt_of_le_of_lt (lowMono h hx e) (t j)
  · exact lt_of_lt_of_le (t i) (highAnti h hx e)

def fits (h : d.Inputs K) (hx : fn d.N d.N x) (a : Money h.zf) :=
  ∀ i, low h hx i ≤ a ∧ a < high h hx i

theorem realize (h : d.Inputs K) (hx : d.num x) : ∃ a, fits h hx.1 a := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  obtain ⟨f,hf,ef⟩ := trackedLow h hx.1
  obtain ⟨L,hL⟩ := z.repl d.w (IU842.G f) (by fm) hf.2
  have ub (i : NatI h.zf) : ∀ t, E t L →
      IU842.cut d.z d.w t ∧ IU842.sub t (high h hx.1 i).val := by
    intro t ht
    obtain ⟨j,nj,jt⟩ := (hL t).mp ht
    have eq := hf.unique jt (ef ⟨j,nj⟩) nj
    subst t
    exact ⟨(low h hx.1 _).ok,(lowHigh h hx _ i).le⟩
  obtain ⟨a,ea⟩ := z.supMass L (high h hx.1 0) (ub _)
  have bounds (i : NatI h.zf) : a ≤ high h hx.1 i := by
    intro t ht
    obtain ⟨u,hu,tu⟩ := (ea _).mp ht
    exact (ub i u hu).2 t tu
  refine ⟨a,fun i => ⟨?_,?_⟩⟩
  · intro t ht
    exact (ea t).mpr ⟨_,(hL _).mpr ⟨i.val,i.nat,ef i⟩,ht⟩
  · obtain ⟨j,hj,ij,t⟩ := hx.2.2 i.val i.nat
    let k : NatI h.zf := ⟨j,hj⟩
    exact lt_of_le_of_lt (bounds k.next)
      (lt_of_lt_of_le (highStrict h hx.1 k t) (highAnti h hx ij))

theorem fitsLe (h : d.Inputs K) {hx : fn d.N d.N x} {a b : Money h.zf}
    (fa : fits h hx a) (lo : ∀ i, low h hx i ≤ b) : a ≤ b := by
  apply NN.squeeze
  intro i
  refine (fa i).2.le.trans ?_
  rw [highEq]
  exact add_le_add (lo i) (gridSmall h i)

theorem fitUnique (h : d.Inputs K) {hx : fn d.N d.N x} {a b : Money h.zf}
    (fa : fits h hx a) (fb : fits h hx b) : a = b :=
  le_antisymm (fitsLe h fa fun i => (fb i).1) (fitsLe h fb fun i => (fa i).1)

theorem valLe (h : d.Inputs K) {hx : fn d.N d.N x} {hy : fn d.N d.N y}
    {a b : Money h.zf} (fa : fits h hx a) (fb : fits h hy b) : le x y ↔ a ≤ b := by
  constructor
  · intro xy
    apply fitsLe h fa
    intro i
    exact ((gridLe h i _ _).mpr
      (xy _ _ _ (digitAt h.zf hx i) (digitAt h.zf hy i))).trans (fb i).1
  · intro ab i k l ik il
    let j : NatI h.zf := ⟨i,(apTyped hx.1 ik).1⟩
    rw [apUnique hx ik (digitAt h.zf hx j),apUnique hy il (digitAt h.zf hy j)]
    change dig h.zf hx j ≤ dig h.zf hy j
    by_contra no
    have u := (gridLe h j _ _).mpr (NN.nextLe (lt_of_not_ge no))
    exact (fb j).2.not_ge (u.trans (((fa j).1).trans ab))

theorem graphUnique (h : d.Inputs K) {hx : fn d.N d.N x} {hy : fn d.N d.N y}
    {a : Money h.zf} (fa : fits h hx a) (fb : fits h hy a) : x = y := by
  have xy := (valLe h fa fb).mpr le_rfl
  have yx := (valLe h fb fa).mpr le_rfl
  apply graphExt h.zf hx.1 hy.1
  intro i b
  constructor
  · intro ib
    obtain ⟨c,⟨_,ic⟩,_⟩ := hy.2 _ (apTyped hx.1 ib).1
    exact (zf842 h.zf).antisymm (yx _ _ _ ic ib) (xy _ _ _ ib ic) ▸ ic
  · intro ib
    obtain ⟨c,⟨_,ic⟩,_⟩ := hx.2 _ (apTyped hy.1 ib).1
    exact (zf842 h.zf).antisymm (xy _ _ _ ic ib) (yx _ _ _ ib ic) ▸ ic
end
end IU841.Link

import IU841DigitMass

open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

theorem floorExists (h : d.Inputs K) (a : Money h.zf) (i : NatI h.zf) :
    ∃ k, grid h i k ≤ a ∧ a < grid h i k.next := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  let P (k : M) := ∃ u, gridCode d i.val k u ∧ ¬ IU842.sub u a.val
  have e (k : NatI h.zf) : P k.val ↔ a < grid h i k := by
    unfold P
    simp only [gridCodeIff h i k,exists_eq_left]
    exact (show (¬ grid h i k ≤ a) ↔ a < grid h i k from not_le)
  obtain ⟨p,np⟩ := z.bound a.ok
  let j := (p.n * Dn h i).next
  have pj : p < Q.grid (denomPos h i) j := by
    change p.n * Dn h i < j * p.d
    exact lt_of_lt_of_le (NN.nextGt _) (show j ≤ j * p.d from by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ p.d from NN.nextLe p.pos) (NN.nonneg j))
  have t : a < grid h i j := lt_of_le_of_lt
    (le_of_not_gt (fun gt => np ((Mass.read_lt p a).mpr gt))) (Mass.realLt pj)
  obtain ⟨k,nk,pk,least⟩ := z.subsetLeast P (by fm) ⟨_,j.nat,(e j).mpr t⟩
  let l : NatI h.zf := ⟨k,nk⟩
  have al := (e l).mp pk
  have pos : 0 < l := by
    by_contra no
    have eq := le_antisymm (le_of_not_gt no) (NN.nonneg _)
    rw [eq,gridZero] at al
    exact al.not_ge (Mass.nn _)
  obtain ⟨r,hr⟩ := NN.predecessor pos
  rw [NN.addOne] at hr
  refine ⟨r,?_,by rw [hr]; exact al⟩
  have rl : r < l := hr ▸ NN.nextGt r
  exact le_of_not_gt (fun bad => least _ rl ((e r).mpr bad))

def floorCode (d : Data M) (a i k : M) :=
  ∃ l u v, IU842.succ k l ∧ gridCode d i k u ∧ gridCode d i l v ∧
    IU842.sub u a ∧ ¬ IU842.sub v a

theorem floorIff (h : d.Inputs K) (a : Money h.zf) (i k : NatI h.zf) :
    floorCode d a.val i.val k.val ↔ grid h i k ≤ a ∧ a < grid h i k.next := by
  constructor
  · rintro ⟨l,u,v,s,gu,gv,lo,hi⟩
    obtain rfl := h.zf.unique s k.step
    obtain rfl := (gridCodeIff h i k u).mp gu
    obtain rfl := (gridCodeIff h i k.next v).mp gv
    exact ⟨lo,lt_of_not_ge hi⟩
  · rintro ⟨lo,hi⟩
    exact ⟨_,_,_,k.step,(gridCodeIff h i k _).mpr rfl,
      (gridCodeIff h i k.next _).mpr rfl,lo,hi.not_ge⟩

theorem floorUnique (h : d.Inputs K) (a : Money h.zf) (i k l : NatI h.zf)
    (fk : grid h i k ≤ a ∧ a < grid h i k.next)
    (fl : grid h i l ≤ a ∧ a < grid h i l.next) : k = l := by
  apply le_antisymm
  · exact le_of_not_gt fun lt => fl.2.not_ge (((gridLe h i _ _).mpr (NN.nextLe lt)).trans fk.1)
  · exact le_of_not_gt fun lt => fk.2.not_ge (((gridLe h i _ _).mpr (NN.nextLe lt)).trans fl.1)

theorem floorGraph (h : d.Inputs K) (a : Money h.zf) :
    ∃ x, ∃ hx : fn d.N d.N x, fits h hx a := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨f,hf,ef⟩ := (zf842 h.zf).graph d.w d.w (floorCode d a.val) (by fm) (by
    intro i hi
    let j : NatI h.zf := ⟨i,hi⟩
    obtain ⟨k,hk⟩ := floorExists h a j
    refine ⟨_,⟨k.nat,(floorIff h a j k).mpr hk⟩,?_⟩
    rintro v ⟨nv,fv⟩
    exact congrArg NN.val (floorUnique h a j ⟨v,nv⟩ k
      ((floorIff h a j ⟨v,nv⟩).mp fv) hk))
  have ff : fn d.N d.N f := fn842.mp hf
  exact ⟨f,ff,fun i => (floorIff h a i (dig h.zf ff i)).mp
    (((ef _ _).mp (digitAt h.zf ff i)).2.2)⟩

theorem discrete (h : d.ZF) {k v : NatI h} (lo : k < v.next) (hi : v < k.next.next) :
    v = k ∨ v = k.next := by
  have vk : k ≤ v := le_of_not_gt fun lt => lo.not_ge (NN.nextLe lt)
  rcases lt_or_eq_of_le vk with lt|eq
  · exact .inr (le_antisymm (le_of_not_gt fun gt => hi.not_ge (NN.nextLe gt)) (NN.nextLe lt))
  · exact .inl eq.symm

theorem fitStep (h : d.Inputs K) {hx : fn d.N d.N x} {a : Money h.zf}
    (fa : fits h hx a) (i : NatI h.zf) :
    let k := dig h.zf hx i
    dig h.zf hx i.next = k+k ∨ dig h.zf hx i.next = (k+k).next := by
  let k := dig h.zf hx i
  apply discrete h.zf
  · apply (gridLt h i.next _ _).mp
    rw [gridStep]
    exact lt_of_le_of_lt (fa i).1 (fa i.next).2
  · apply (gridLt h i.next _ _).mp
    rw [← twoNext h.zf,gridStep]
    exact lt_of_le_of_lt (fa i.next).1 (fa i).2

theorem fitNum (h : d.Inputs K) {hx : fn d.N d.N x} {a : Money h.zf}
    (fa : fits h hx a) : d.num x := by
  refine ⟨hx,?_,?_⟩
  · intro n nn
    let i : NatI h.zf := ⟨n,nn⟩
    rcases fitStep h fa i with eq|eq
    · exact .inl ((roundStep h hx i).mpr eq)
    · right
      refine ⟨_,_,_,i.step,digitAt h.zf hx i,digitAt h.zf hx i.next,
        _,addVal h.zf _ _,?_⟩
      rw [eq]
      exact NN.step _
  · intro n nn
    let i : NatI h.zf := ⟨n,nn⟩
    by_contra no
    have tail := trackedTail h.zf (trackedHigh h hx) i (by
      intro j ij
      rcases fitStep h fa j with e|e
      · exact (no ⟨_,j.nat,ij,(roundStep h hx j).mpr e⟩).elim
      · unfold high
        rw [← gridStep h j, twoNext, e])
    apply (fa i).2.not_ge
    apply NN.squeeze
    intro j
    let k := max i j
    refine (tail k (le_max_left _ _)).trans ?_
    rw [highEq]
    apply add_le_add (fa k).1
    apply (gridSmall h _).trans
    rcases lt_or_eq_of_le (show j ≤ k from le_max_right _ _) with lt|eq
    · exact (NN.feeLt lt).le
    · exact le_of_eq (congrArg NN.fee eq.symm)

theorem massToNum (h : d.Inputs K) (a : Money h.zf) :
    ∃ x, ∃ hx : d.num x, fits h hx.1 a := by
  obtain ⟨x,hx,f⟩ := floorGraph h a
  exact ⟨x,fitNum h f,f⟩
end
end IU841.Link

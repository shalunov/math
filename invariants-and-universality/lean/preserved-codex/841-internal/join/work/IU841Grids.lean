import IU841Scale

open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

def gridCode (d : Data M) (i k u : M) :=
  ∃ m, IU842.G d.I i m ∧ IU842.cut d.z d.w u ∧ ∀ a b, IU842.rat d.z d.w a b →
    (IU842.G u a b ↔ IU842.ratioLt d.w a b k m)

theorem gridCodeIff (h : d.Inputs K) (i k : NatI h.zf) (u : M) :
    gridCode d i.val k.val u ↔ u = (grid h i k).val := by
  have iff' (a b : M) (t : IU842.rat d.z d.w a b) :
      IU842.G (grid h i k).val a b ↔ IU842.ratioLt d.w a b k.val (Dn h i).val :=
    (Mass.rational (Q.ofRat (zf842 h.zf) t) (Q.grid (denomPos h i) k)).trans
      (NN.ratio (i := (Q.ofRat (zf842 h.zf) t).n) (j := (Q.ofRat (zf842 h.zf) t).d)
        (k := k) (l := Dn h i)).symm
  constructor
  · rintro ⟨m,im,c,e⟩
    rw [apUnique h.unitCode.1.1 im (digitAt h.zf h.unitCode.1.1 i)] at e
    exact (zf842 h.zf).cutExt c (grid h i k).ok fun a b ab =>
      (e _ _ ab).trans (iff' _ _ ab).symm
  · rintro rfl
    exact ⟨_,digitAt h.zf _ i,(grid h i k).ok,iff'⟩

def tracked (h : d.ZF) (v : NatI h → Money h) :=
  ∃ f, IU842.fn f (IU842.N d.w) (IU842.cut d.z d.w) ∧
    ∀ i : NatI h, IU842.G f i.val (v i).val

def low (h : d.Inputs K) (hx : fn d.N d.N x) (i : NatI h.zf) :=
  grid h i (dig h.zf hx i)
def high (h : d.Inputs K) (hx : fn d.N d.N x) (i : NatI h.zf) :=
  grid h i (dig h.zf hx i).next

theorem trackedLow (h : d.Inputs K) (hx : fn d.N d.N x) : tracked h.zf (low h hx) := by
  have : Nonempty M := ⟨d.z⟩
  let P (i u : M) := ∃ k, IU842.G x i k ∧ gridCode d i k u
  have e (i : NatI h.zf) (u : M) : P i.val u ↔ u = (low h hx i).val := by
    rw [show (low h hx i).val = (grid h i (dig h.zf hx i)).val from rfl,← gridCodeIff]
    exact ⟨fun ⟨_,ik,cu⟩ => apUnique hx ik (digitAt h.zf hx i) ▸ cu,
      fun cu => ⟨_,digitAt h.zf hx i,cu⟩⟩
  obtain ⟨f,hf,ef⟩ := (zf842 h.zf).assign d.w P (by fm) (IU842.cut d.z d.w)
    (fun i hi => ⟨_,(e ⟨i,hi⟩ _).mpr rfl,fun _ u => (e ⟨i,hi⟩ _).mp u⟩)
    (fun _ _ _ ⟨_,_,_,_,c,_⟩ => c)
  exact ⟨f,hf,fun i => (ef _ _).mpr ⟨i.nat,(e i _).mpr rfl⟩⟩

theorem trackedHigh (h : d.Inputs K) (hx : fn d.N d.N x) : tracked h.zf (high h hx) := by
  have : Nonempty M := ⟨d.z⟩
  let P (i u : M) := ∃ k l, IU842.G x i k ∧ IU842.succ k l ∧ gridCode d i l u
  have e (i : NatI h.zf) (u : M) : P i.val u ↔ u = (high h hx i).val := by
    unfold high
    rw [← gridCodeIff]
    constructor
    · rintro ⟨k,l,ik,s,cu⟩
      rw [apUnique hx ik (digitAt h.zf hx i)] at s
      exact h.zf.unique s (dig h.zf hx i).step ▸ cu
    · exact fun cu => ⟨_,_,digitAt h.zf hx i,(dig h.zf hx i).step,cu⟩
  obtain ⟨f,hf,ef⟩ := (zf842 h.zf).assign d.w P (by fm) (IU842.cut d.z d.w)
    (fun i hi => ⟨_,(e ⟨i,hi⟩ _).mpr rfl,fun _ u => (e ⟨i,hi⟩ _).mp u⟩)
    (fun _ _ _ ⟨_,_,_,_,_,_,c,_⟩ => c)
  exact ⟨f,hf,fun i => (ef _ _).mpr ⟨i.nat,(e i _).mpr rfl⟩⟩

theorem internalTail (h : d.ZF) (P : NatI h → Prop) (A : M → Prop) (da : IU842.D₁ A)
    (eq : ∀ i : NatI h, P i ↔ A i.val) (i : NatI h) (base : P i)
    (step : ∀ j, i ≤ j → P j → P j.next) : ∀ j, i ≤ j → P j := by
  have : Nonempty M := ⟨d.z⟩
  have de : IU842.D₁ (fun n => IU842.sub i.val n → A n) := by
    unfold IU842.D₁
    apply IU842.D.imp
    · fm
    · exact da
  refine internalInd h (fun j => i ≤ j → P j) _ de
    (fun j => imp_congr Iff.rfl (eq j)) ?_ ?_
  · intro iz
    exact le_antisymm iz (NN.nonneg _) ▸ base
  · intro j ih ij
    rcases lt_or_eq_of_le ij with lt|e
    · apply step j _ (ih _)
      all_goals
        by_contra no
        have a := NN.nextLe (lt_of_not_ge no)
        exact lt.not_ge a
    · exact e ▸ base

theorem trackedTail (h : d.ZF) {v : NatI h → Money h} (tv : tracked h v)
    (i : NatI h) (step : ∀ j, i ≤ j → v j ≤ v j.next) : ∀ j, i ≤ j → v i ≤ v j := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨f,hf,ef⟩ := tv
  refine internalTail h (fun j => v i ≤ v j)
    (fun n => ∀ b, IU842.G f n b → IU842.sub (v i).val b) (by fm)
    (fun j => ⟨fun t _ nb => ?_,fun t => t _ (ef j)⟩) i le_rfl
    (fun j ij a => a.trans (step j ij))
  exact hf.unique (ef j) nb j.nat ▸ (show IU842.sub (v i).val (v j).val from t)

theorem trackedAnti (h : d.ZF) {v : NatI h → Money h} (tv : tracked h v)
    (step : ∀ j, v j.next ≤ v j) (i : NatI h) : ∀ j, i ≤ j → v j ≤ v i := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨f,hf,ef⟩ := tv
  refine internalTail h (fun j => v j ≤ v i)
    (fun n => ∀ b, IU842.G f n b → IU842.sub b (v i).val) (by fm)
    (fun j => ⟨fun t _ nb => ?_,fun t => t _ (ef j)⟩) i le_rfl
    (fun j _ a => (step j).trans a)
  exact hf.unique (ef j) nb j.nat ▸ (show IU842.sub (v j).val (v i).val from t)

theorem highEq (h : d.Inputs K) (hx : fn d.N d.N x) (i : NatI h.zf) :
    high h hx i = low h hx i + grid h i 1 := by
  rw [high,low,← gridAdd,NN.addOne]

theorem roundStep (h : d.Inputs K) (hx : fn d.N d.N x) (i : NatI h.zf) :
    d.dbl x i.val ↔ dig h.zf hx i.next = dig h.zf hx i + dig h.zf hx i := by
  constructor
  · rintro ⟨j,a,c,sj,ia,jc,t⟩
    have ij := h.zf.unique sj i.step
    subst j
    rw [apUnique hx ia (digitAt h.zf hx i),apUnique hx jc (digitAt h.zf hx i.next)] at t
    exact (plusVal h.zf t).symm
  · intro eq
    refine ⟨_,_,_,i.step,digitAt h.zf hx i,digitAt h.zf hx i.next,?_⟩
    rw [eq]
    exact addVal h.zf _ _

theorem stepBits (h : d.Inputs K) (hx : d.num x) (i : NatI h.zf) :
    let k := dig h.zf hx.1 i
    dig h.zf hx.1 i.next = k+k ∨ dig h.zf hx.1 i.next = (k+k).next := by
  rcases hx.2.1 i.val i.nat with t | ⟨j,a,c,sj,ia,jc,b,t,s⟩
  · exact .inl ((roundStep h hx.1 i).mp t)
  · have ij := h.zf.unique sj i.step
    subst j
    rw [apUnique hx.1 ia (digitAt h.zf hx.1 i)] at t
    have eq := addUnique h.zf t (addVal h.zf _ _)
    right
    exact NN.ext ((apUnique hx.1 jc (digitAt h.zf hx.1 i.next)).symm.trans
      (h.zf.unique (eq ▸ s) (NN.step _)))

end
end IU841.Link

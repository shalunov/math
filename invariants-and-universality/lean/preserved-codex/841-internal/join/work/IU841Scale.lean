import IU841Comparison

open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

abbrev NatI (h : d.ZF) := NN (zf842 h)
abbrev Money (h : d.ZF) := Mass (zf842 h)
abbrev Frac (h : d.ZF) := Q (zf842 h)

theorem traceSum (h : d.ZF) (a : d.na x y v) : IU842.nsum d.z d.w x y v := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h
  obtain ⟨nx,ny,_,k,f,sy,hf,fx,fv,step⟩ := a
  have H := z.induct (fun i => IU842.e i k → ∀ w, IU842.G f i w → IU842.nsum d.z d.w x i w)
    (by fm) (by
      intro _ w fw
      exact apUnique hf fx fw ▸ z.sumZero nx) (by
      intro i j _ sj ih jk w jw
      have ij := (sj _).mpr (Or.inr rfl)
      have iy : E i y := by
        rcases (sy _).mp jk with jy|rfl
        · exact h.transitiveNat _ ny _ jy _ ij
        · exact ij
      have ik := (sy _).mpr (Or.inl iy)
      obtain ⟨u,⟨_,iu⟩,_⟩ := hf.2 i ik
      exact z.sumStep (ih ik _ iu) sj (step i j u w iy sj iu jw))
  exact H y ny ((sy _).mpr (.inr rfl)) v fv

theorem addVal (h : d.ZF) (i j : NatI h) : d.na i.val j.val (i+j).val := by
  obtain ⟨v,a⟩ := addExists h i.nat j.nat
  exact (zf842 h).sumUnique (traceSum h a) (NN.add i j) ▸ a

theorem plusVal (h : d.ZF) {i j k : NatI h} (a : d.na i.val j.val k.val) :
    i + j = k := NN.ext (addUnique h (addVal h _ _) a)

theorem nextEq (h : d.ZF) {i j : NatI h} (a : sc i.val j.val) : i.next = j :=
  NN.ext (h.unique i.step a)

theorem oneVal (h : d.ZF) : (1 : NatI h).val = d.o := h.unique (NN.step 0) h.one

def dig (h : d.ZF) {f : M} (hf : fn d.N d.N f) (i : NatI h) : NatI h :=
  ⟨(hf.2 _ i.nat).choose,(hf.2 _ i.nat).choose_spec.1.1⟩

theorem digitAt (h : d.ZF) {f : M} (hf : fn d.N d.N f) (i : NatI h) :
    ap f i.val (dig h hf i).val := (hf.2 _ i.nat).choose_spec.1.2

theorem valueAt (h : d.ZF) {f : M} (hf : fn d.N d.N f) {i k : NatI h}
    (a : ap f i.val k.val) : dig h hf i = k := NN.ext (apUnique hf (digitAt h hf i) a)

theorem internalInd (h : d.ZF) (P : NatI h → Prop) (A : M → Prop)
    (da : IU842.D₁ A) (eq : ∀ i : NatI h, P i ↔ A i.val)
    (zero : P 0) (next : ∀ i, P i → P i.next) : ∀ i, P i := by
  have ss : ∀ i j, d.N i → sc i j → A i → A j := by
    intro i j ni sj ai
    let t : NatI h := ⟨i,ni⟩
    have jt : t.next.val = j := h.unique t.step sj
    exact jt ▸ (eq _).mp (next t ((eq t).mpr ai))
  exact fun i => (eq i).mpr ((zf842 h).induct A da ((eq 0).mp zero) ss _ i.nat)

def Dn (h : d.Inputs K) := dig h.zf h.unitCode.1.1

theorem denomZero (h : d.Inputs K) : Dn h 0 = 1 := by
  apply NN.ext
  rw [oneVal]
  exact apUnique h.unitCode.1.1 (digitAt h.zf _ 0) h.unitCode.2.1

theorem denomStep (h : d.Inputs K) (i : NatI h.zf) : Dn h i.next = Dn h i + Dn h i :=
  (plusVal h.zf (unitStep h i.nat i.step (digitAt h.zf _ i) (digitAt h.zf _ i.next))).symm

theorem denomLarge (h : d.Inputs K) (i : NatI h.zf) : i < Dn h i := by
  have : Nonempty M := ⟨d.z⟩
  refine internalInd h.zf (fun i => i < Dn h i)
    (fun n => ∀ a, IU842.G d.I n a → IU842.e n a) (by fm) ?_ ?_ ?_ i
  · intro j
    exact ⟨fun t _ u => apUnique h.unitCode.1.1 (digitAt h.zf _ j) u ▸
      (show E j.val (Dn h j).val from t),fun a => a _ (digitAt h.zf _ j)⟩
  · rw [denomZero]
    exact zero_lt_one
  · intro j hj
    rw [denomStep]
    have pos := lt_of_le_of_lt (NN.nonneg _) hj
    exact lt_of_le_of_lt (NN.nextLe hj) (lt_add_of_pos_right _ pos)

theorem denomPos (h : d.Inputs K) (i : NatI h.zf) : 0 < Dn h i :=
  lt_of_le_of_lt (NN.nonneg i) (denomLarge h i)

theorem realAdd (h : d.ZF) (p q : Frac h) :
    Mass.real (p+q) = Mass.real p + Mass.real q := by
  have z := zf842 h
  have plus := Mass.sum (Mass.real p) (Mass.real q)
  apply le_antisymm
  · by_contra no
    obtain ⟨a,b,r,s,na,nb,ar,bs,t⟩ :=
      z.upperOffers (Mass.real p).ok (Mass.real q).ok (Mass.real (p+q)).ok plus no
    have pa := Q.le_of_not_lt (fun lt => na ((Mass.rational _ _).mpr lt))
    have qb := Q.le_of_not_lt (fun lt => nb ((Mass.rational _ _).mpr lt))
    exact ((Mass.rational _ _).mp t).not_ge (Q.plusLe (pa.trans ar.le) (qb.trans bs.le))
  · apply z.compareCuts (Mass.real p + Mass.real q).ok (Mass.real (p+q)).ok
    intro r hr
    obtain ⟨a,b,pa,pb,lt⟩ := z.budgetSplit (Mass.real p).ok (Mass.real q).ok plus r hr
    have le : ∀ a p : Frac h, IU842.permits (Mass.real p).val a → a ≤ p := by
      rintro a p (az|ha)
      · exact (Q.leZero az).trans (Q.nonneg _)
      · exact ((Mass.rational a p).mp ha).le
    exact (Mass.rational _ _).mpr (lt_of_lt_of_le lt (Q.plusLe (le _ _ pa) (le _ _ pb)))

def grid (h : d.Inputs K) (i k : NatI h.zf) : Money h.zf :=
  Mass.real (Q.grid (denomPos h i) k)

theorem gridAdd (h : d.Inputs K) (i k l : NatI h.zf) :
    grid h i (k+l) = grid h i k + grid h i l := by
  unfold grid
  rw [← realAdd h.zf]
  have t := Q.gridAdd (denomPos h i) k l
  exact le_antisymm (Mass.realLe t.1) (Mass.realLe t.2)

theorem gridLe (h : d.Inputs K) (i k l : NatI h.zf) :
    grid h i k ≤ grid h i l ↔ k ≤ l := by
  refine ⟨fun t => le_of_not_gt fun lt => ?_,fun e =>
    Mass.realLe ((Q.gridLe _ _ _).mpr e)⟩
  exact (Mass.realLt (show Q.grid (denomPos h i) l < Q.grid (denomPos h i) k from
    mul_lt_mul_of_pos_right lt (denomPos h i))).not_ge t

theorem gridLt (h : d.Inputs K) (i k l : NatI h.zf) :
    grid h i k < grid h i l ↔ k < l := by
  rw [← not_le,gridLe,not_le]

theorem gridStep (h : d.Inputs K) (i k : NatI h.zf) :
    grid h i.next (k+k) = grid h i k := by
  have e : (k+k)*Dn h i = k*Dn h i.next := by rw [denomStep, add_mul, mul_add]
  exact le_antisymm (Mass.realLe (show Q.grid (denomPos h i.next) (k+k) ≤
    Q.grid (denomPos h i) k from e.le)) (Mass.realLe e.ge)

theorem gridZero (h : d.Inputs K) (i : NatI h.zf) : grid h i 0 = 0 := by
  apply le_antisymm _ (Mass.nn _)
  rw [← Mass.realZero]
  exact Mass.realLe (Q.leZero rfl)

theorem gridSmall (h : d.Inputs K) (i : NatI h.zf) : grid h i 1 ≤ i.fee := by
  apply Mass.realLe
  change 1 * i.next ≤ 1 * Dn h i
  rw [one_mul,one_mul]
  exact NN.nextLe (denomLarge h i)

end
end IU841.Link

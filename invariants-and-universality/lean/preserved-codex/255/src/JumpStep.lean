import JumpBank

open Set Filter Function TopologicalSpace MeasureTheory
open scoped Topology
open InvariantsUniversality.LeastSupports.IdealField

namespace InvariantsUniversality.LeastSupports.IdealJumpPortable

variable {L Y P : Type} [Countable L] [MetricSpace Y] [MeasurableSpace Y]
  {e : ℕ ≃ (L × ℕ) × ℕ} {a : Plan e Y P} {n : ℕ}


structure Step (l : Frame a n) where
  out : Frame a (n+1)
  s : SlotIndex L
  k : ℕ
  cell : s.1 = (e n).1
  high : max n l.cap ≤ s.2.1
  mark : s.2.1 ≤ k
  cap : out.cap = k+1
  sub : out.base ⊆ l.base
  bit : ∀ d ∈ out.base, slotShift s d.2 s.1 k = true
  nest : ∀ j, a.start j ≤ n → closure (out.U j) ⊆ l.U j
  small : ∀ j, a.start j ≤ n → ∀ y ∈ out.U j, ∀ z ∈ out.U j, dist y z < 1 / ((n:ℝ)+1)
  extend : ∀ j, a.start j ≤ n → ∀ x, ∃ i, out.p j (out.idx x) = child (l.p j (l.idx x)) i
  read : ∀ d x i b, out.cols d (out.idx x) i b = Bool.xor (l.cols d (l.idx x) i b)
    (if x (e n).1 (e n).2 then slotShift s d.2 i b else false)

theorem step_exists {J : Set ℕ} (hJ : J = {0} ∨ J = univ)
    [SecondCountableTopology Y] [BorelSpace Y] {u : ℕ ≃ (J × ℕ) × ℕ}
    {b : Plan u Y P} (l : Frame b n) : Nonempty (Step l) := by
  classical
  let _ := l.fin
  obtain ⟨s,k,C,T,f,hs,ht,hf,hk,hC,hCne,hsub,hbit,hT,hg⟩ := refine_all hJ l
  let pick (x : CellBase J) := (l.idx x,x (u n).1 (u n).2)
  let U (j : P) := if h : b.start j ≤ n then T ⟨j,h⟩ else b.tag j
  let p (j : P) (i : l.ι × Bool) :=
    if h : b.start j ≤ n then child (l.p j i.1) (f ⟨j,h⟩ i) else emptyWord
  have hp (j : P) (hj : b.start j < n+1) (α : Ordinal.{0}) (ha : (Iio α).Countable) :
      ∀ᶠ d in residual (Parameters J), d ∈ C →
        {y | y ∈ U j ∧ ∀ x, (doubleColumns s l.cols d (pick (b.route j x)),y) ∈
          stage b.W α (p j (pick (b.route j x)))} ∉ b.I d.1 := by
    have h : b.start j ≤ n := Nat.le_of_lt_succ hj
    filter_upwards [hg α ha] with d hd
    intro hdC hsmall
    apply hd hdC ⟨j,h⟩
    refine b.ideal.down _ ?_ hsmall
    intro y hy
    refine ⟨by simpa only [U,dite_eq_left h] using hy.1,?_⟩
    intro x
    rw [show p j (pick (b.route j x)) = _ from dite_eq_left h]
    apply hy.2 (pick (b.route j x))
    exact Finset.mem_product.2 ⟨(l.roster_iff j _).2 ⟨x,rfl⟩,Finset.mem_univ _⟩
  have hi (d q : Parameters J) (h : d.1 = q.1)
      (hh : ∀ w ∈ insert s l.used, d.2 w = q.2 w) :
      doubleColumns s l.cols d = doubleColumns s l.cols q := by
    have old (w) (hw : w ∈ l.used) := hh w (Finset.mem_insert_of_mem hw)
    have hs' : slotShift s d.2 = slotShift s q.2 := by
      funext i j
      unfold slotShift
      rw [hh s (Finset.mem_insert_self _ _)]
    have he : (slotTranslate s d).1 = (slotTranslate s q).1 := by
      simp only [slotTranslate,h,hs']
    funext z
    rcases z with ⟨z,t⟩
    cases t
    · exact congrFun (l.ignore d q h old) z
    · exact congrFun (l.ignore _ _ he old) z
  have trans (w : SlotIndex J) (d : Parameters J) (z : l.ι × Bool) (i : J × ℕ) (j : ℕ) :
      doubleColumns s l.cols (slotTranslate w d) z i j =
        Bool.xor (doubleColumns s l.cols d z i j) (slotShift w d.2 i j) := by
    rcases z with ⟨z,t⟩
    cases t
    · exact l.translate w d z i j
    · change l.cols (slotTranslate s (slotTranslate w d)) z i j =
        Bool.xor (l.cols (slotTranslate s d) z i j) (slotShift w d.2 i j)
      rw [l.translate,l.translate,l.translate]
      change Bool.xor (Bool.xor (l.cols d z i j) (slotShift w d.2 i j)) (slotShift s d.2 i j) = _
      rw [Bool.xor_assoc,Bool.xor_assoc,Bool.xor_comm (slotShift w d.2 i j)]
  have atBase (d : Parameters J) (i : l.ι × Bool) :
      b.I (doubleColumns s l.cols d i) = b.I d.1 := by
    unfold doubleColumns
    rw [l.atBase]
    split
    · exact (ideal_at_slot b.inv s d).symm
    · rfl
  have agree (x y : CellBase J) (h : ∀ i < n+1, x (u i).1 (u i).2 = y (u i).1 (u i).2) :
      pick x = pick y :=
    Prod.ext (l.agree _ _ fun i h' => h i (Nat.lt_succ_of_lt h')) (h n (Nat.lt_succ_self n))
  have op (j : P) : IsOpen (U j) := by
    unfold U
    split
    · exact (hT _).1
    · exact (b.clopen j).isOpen
  have initial (j : P) (h : n+1 ≤ b.start j) :
      U j = b.tag j ∧ ∀ i, p j i = emptyWord := by
    simp only [U,p,dite_eq_right (Nat.not_le_of_gt h),implies_true,and_self]
  let o : Frame b (n+1) := ⟨l.ι × Bool,inferInstance,pick,doubleColumns s l.cols,C,
    insert s l.used,k+1,hC,hCne,continuous_doubleColumns s l.cont,hi,trans,atBase,agree,
    U,p,op,initial,hp⟩
  refine ⟨⟨o,s,k,hs,ht,hk,rfl,hsub,hbit,?_,?_,?_,?_⟩⟩
  · intro j h
    change closure (U j) ⊆ _
    simpa only [U,dite_eq_left h] using (hT ⟨j,h⟩).2.1
  · intro j h
    simpa only [o,U,dite_eq_left h] using (hT ⟨j,h⟩).2.2
  · intro j h x
    exact ⟨f ⟨j,h⟩ (pick x),by simp only [o,p,dite_eq_left h,pick]⟩
  · intro d x i j
    change doubleColumns s l.cols d (l.idx x,x (u n).1 (u n).2) i j = _
    cases x (u n).1 (u n).2
    · exact (Bool.xor_false _).symm
    · exact l.translate s d (l.idx x) i j

end InvariantsUniversality.LeastSupports.IdealJumpPortable

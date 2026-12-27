import IU846OracleForm

/-! The nine constructor names are fixed externally, but both subprograms
and the index of every syntax tree are internal natural numbers. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU822Internal.Oracle
open IU842 (NN D Coord)
namespace IU846.Machine
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K i j p q e r f g t x y : M}
noncomputable section

def index (z : d.ZF) : ℕ → NatI z
  | 0 => 0
  | n+1 => (index z n).next

theorem indexInj (z : d.ZF) : Function.Injective (index z) :=
  (strictMono_nat_of_lt_succ (f := index z) (fun n => NN.nextGt (index z n))).injective

def stamp (z : d.ZF) (k : ℕ) (i j e : M) :=
  ∃ p q, IU842.numPair d.z d.w i j p ∧ IU842.numPair d.z d.w (index z k).val p q ∧
    IU842.succ q e

theorem stampExists (z : d.ZF) (k : ℕ) (ni : d.N i) (nj : d.N j) :
    ∃ e, d.N e ∧ stamp z k i j e := by
  have h := zf842 z
  obtain ⟨p,ip,_⟩ := h.numPairExists ni nj
  obtain ⟨q,pq,_⟩ := h.numPairExists (index z k).nat (IU842.ZF.numPairNat ip)
  obtain ⟨e,ne,qe⟩ := h.next (IU842.ZF.numPairNat pq)
  exact ⟨e,ne,p,q,ip,pq,qe⟩

theorem decode {z : d.ZF} {k l : ℕ}
    (a : stamp z k i j e) (b : stamp z l p q e) : k = l ∧ i = p ∧ j = q := by
  obtain ⟨s,t,u,v,w⟩ := a
  obtain ⟨s',t',u',v',w'⟩ := b
  let m : NatI z := ⟨t,IU842.ZF.numPairNat v⟩
  let n : NatI z := ⟨t',IU842.ZF.numPairNat v'⟩
  have eq : m.next = n.next := NN.ext
    (((zf842 z).uniqueSucc m.step w).trans ((zf842 z).uniqueSucc n.step w').symm)
  rw [← NN.addOne,← NN.addOne] at eq
  have tt : t = t' := congrArg NN.val (add_right_cancel eq)
  subst t'
  obtain ⟨kl,rfl⟩ := (zf842 z).numPairUnique v v'
  exact ⟨indexInj z (NN.ext kl),(zf842 z).numPairUnique u u'⟩

theorem pairGrowth {z : d.ZF} (a b : NatI z) : a+b ≤ (a+b)*(a+b)+a := by
  have low : a+b ≤ (a+b)*(a+b) := by
    rcases (NN.nonneg (a+b)).eq_or_lt with hz|pos
    · rw [← hz,zero_mul]
    have unit : (1 : NatI z) ≤ a+b := NN.nextLe pos
    exact (one_mul (a+b)).ge.trans (mul_le_mul_of_nonneg_right unit (NN.nonneg _))
  exact low.trans (le_add_of_nonneg_right (NN.nonneg _))

theorem smaller {z : d.ZF} {k : ℕ} (a : stamp z k i j e) : E i e ∧ E j e := by
  obtain ⟨s,t,u,v,w⟩ := a
  let I : NatI z := ⟨i,u.1⟩
  let J : NatI z := ⟨j,u.2.1⟩
  let S : NatI z := ⟨s,IU842.ZF.numPairNat u⟩
  let T : NatI z := ⟨t,IU842.ZF.numPairNat v⟩
  have x : I+J ≤ S := (pairGrowth I J).trans
    (NN.ext ((NN.pairSpec I J).mp u) : S = _).ge
  have y : index z k + S ≤ T := (pairGrowth _ _).trans
    (NN.ext ((NN.pairSpec (index z k) S).mp v) : T = _).ge
  have lt : I+J < T.next := lt_of_le_of_lt
    (x.trans ((le_add_of_nonneg_left (NN.nonneg _)).trans y)) (NN.nextGt T)
  rw [← (zf842 z).uniqueSucc T.step w]
  have a : I < T.next := lt_of_le_of_lt (le_add_of_nonneg_right (NN.nonneg J)) lt
  have b : J < T.next := lt_of_le_of_lt (le_add_of_nonneg_left (NN.nonneg I)) lt
  exact ⟨a,b⟩

end
end IU846.Machine

import ICInterpretation

/-! Pairing on the model's naturals for moves and real codes. -/
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k l m n f g p q t : V}
def numPair (z w i j p : V) := N w i ∧ N w j ∧
  ∃ s t, nsum z w i j s ∧ nprod w s s t ∧ nsum z w t i p

namespace NN
variable {h : ZF z w} {a b c d : NN h}

theorem nextLe (lt : a < b) : a.next ≤ b := by
  intro t ta
  rcases (a.step _).mp ta with xa|rfl
  · exact h.transNat b.nat a.val lt t xa
  · exact lt

theorem nextGt (a : NN h) : a < a.next := (a.step a.val).mpr (.inr rfl)

theorem pairStrict (lt : a+b < c+d) :
    (a+b)*(a+b)+a < (c+d)*(c+d)+c := by
  have m : a+b+1 ≤ c+d := by rw [addOne]; exact nextLe lt
  have n : a ≤ a+b := le_add_of_nonneg_right (nonneg _)
  have o : 0 < a+b+1 := by rw [addOne]; exact lt_of_le_of_lt (nonneg _) (nextGt _)
  calc
    _ ≤ (a+b)*(a+b)+(a+b) := add_le_add le_rfl n
    _ = (a+b)*(a+b+1) := by rw [mul_add _ _ 1,mul_one]
    _ < (c+d)*(a+b+1) := mul_lt_mul_of_pos_right lt o
    _ ≤ (c+d)*(c+d) := mul_le_mul_of_nonneg_left m (nonneg _)
    _ ≤ _ := le_add_of_nonneg_right (nonneg _)

theorem pairUnique (eq : (a+b)*(a+b)+a = (c+d)*(c+d)+c) : a = c ∧ b = d := by
  rcases lt_trichotomy (a+b) (c+d) with lt|e|gt
  · exact ((pairStrict lt).ne eq).elim
  · rw [e] at eq
    have ac := add_left_cancel eq
    subst c
    exact ⟨rfl,add_left_cancel e⟩
  · exact ((pairStrict gt).ne eq.symm).elim

theorem pairSpec (a b : NN h) {p : V} :
    numPair z w a.val b.val p ↔ p = ((a+b)*(a+b)+a).val := by
  constructor
  · rintro ⟨_,_,s,t,u,v,r⟩
    rw [h.sumUnique u (add a b)] at v
    rw [h.prodUnique v (mul (a+b) (a+b))] at r
    exact h.sumUnique r (add _ _)
  · rintro rfl
    exact ⟨a.nat,b.nat,_,_,add a b,mul (a+b) (a+b),add _ _⟩
end NN

namespace ZF
variable (h : ZF z w)
include h

theorem numPairExists (ni : N w i) (nj : N w j) :
    ∃! p, numPair z w i j p := by
  let a : NN h := ⟨i,ni⟩
  let b : NN h := ⟨j,nj⟩
  exact ⟨_,(NN.pairSpec a b).mpr rfl,fun _ t => (NN.pairSpec a b).mp t⟩

theorem numPairUnique (u : numPair z w i j p) (v : numPair z w k l p) :
    i = k ∧ j = l := by
  let a : NN h := ⟨i,u.1⟩
  let b : NN h := ⟨j,u.2.1⟩
  let c : NN h := ⟨k,v.1⟩
  let d : NN h := ⟨l,v.2.1⟩
  have eq := (NN.pairSpec a b).mp u |>.symm.trans ((NN.pairSpec c d).mp v)
  have xy := NN.pairUnique (a := a) (b := b) (c := c) (d := d) (NN.ext eq)
  exact ⟨congrArg NN.val xy.1,congrArg NN.val xy.2⟩

omit h in
theorem numPairNat (u : numPair z w i j p) : N w p := by
  obtain ⟨_,_,_,_,_,_,r⟩ := u
  exact r.1

theorem opNatPair : ∃ g, inj g (box w w) (N w) ∧
    ∀ a p, G g a p ↔ ∃ i j, op i j a ∧ numPair z w i j p := by
  have : Nonempty V := ⟨z⟩
  let P := fun a p => ∃ i j, op i j a ∧ numPair z w i j p
  obtain ⟨g,fg,pg⟩ := h.assignOn (h.namedBox w w) P (by fm) (N w) (by
    rintro a ⟨i,j,ni,nj,o⟩
    obtain ⟨p,pp,up⟩ := h.numPairExists ni nj
    refine ⟨p,⟨_,_,o,pp⟩,?_⟩
    rintro q ⟨k,l,o',pq⟩
    rw [(opUnique o' o).1,(opUnique o' o).2] at pq
    exact up q pq) (fun _ _ _ ⟨_,_,_,t⟩ => numPairNat t)
  have eq (a p : V) : G g a p ↔ P a p := (pg _ _).trans (and_iff_right_of_imp
    fun ⟨i,j,o,t⟩ => ⟨i,j,t.1,t.2.1,o⟩)
  refine ⟨g,⟨fg,?_⟩,eq⟩
  intro a b p ap bp
  obtain ⟨i,j,o,u⟩ := (eq _ _).mp ap
  obtain ⟨k,l,o',v⟩ := (eq _ _).mp bp
  rw [(h.numPairUnique v u).1,(h.numPairUnique v u).2] at o'
  exact h.opSingle o o'
end ZF
end IU842

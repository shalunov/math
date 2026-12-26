import ICInternalNat
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

noncomputable section
namespace NN
variable {h : ZF z w}

theorem addZero (a : NN h) : a + 0 = a := ext (h.sumUnique (add a 0) (h.sumZero a.nat))
theorem zeroAdd (a : NN h) : 0 + a = a := ext (h.sumUnique (add 0 a) (h.zeroSum a.nat))
theorem addNext (a b : NN h) : a + b.next = (a+b).next :=
  ext (h.sumUnique (add a b.next) (h.sumStep (add a b) b.step (a+b).step))
theorem addOne (a : NN h) : a + 1 = a.next := (addNext a 0).trans (congrArg next (addZero a))

theorem nextAdd (a : NN h) : ∀ b, a.next + b = (a+b).next := by
  have p := Code.ind ((Code.const a.next).add .ident)
    (((Code.const a).add .ident).add (.const 1)) (by simp only [addZero,addOne]) (by
      intro i ih
      simp only [addOne] at ih ⊢
      rw [addNext,ih,addNext])
  simpa only [addOne] using p

theorem addComm (a : NN h) : ∀ b, a + b = b + a := by
  refine Code.ind ((Code.const a).add .ident) (Code.ident.add (.const a))
    (by rw [addZero,zeroAdd]) ?_
  intro i ih
  rw [addNext,nextAdd,ih]

theorem addAssoc (a b : NN h) : ∀ c, a + b + c = a + (b + c) := by
  refine Code.ind ((Code.const (a+b)).add .ident)
    ((Code.const a).add ((Code.const b).add .ident)) (by rw [addZero,addZero]) ?_
  intro i ih
  rw [addNext,addNext b,addNext,ih]

theorem mulZero (a : NN h) : a * 0 = 0 := ext (h.prodUnique (mul a 0) (h.prodZero _))
theorem mulComm (a b : NN h) : a * b = b * a :=
  ext (h.prodUnique (mul a b) (h.prodSwap (mul b a)))
theorem mulNext (a b : NN h) : a * b.next = a * b + a :=
  ext (h.prodUnique (mul a b.next) (h.prodStep a.nat (mul a b) b.step (add (a*b) a)))
theorem mulOne (a : NN h) : a * 1 = a :=
  ext (h.prodUnique (mul a 1) (h.prodOne a.nat (step 0)))

theorem mulAdd (a b : NN h) : ∀ c, a * (b + c) = a * b + a * c := by
  refine Code.ind ((Code.const a).mul ((Code.const b).add .ident))
    ((Code.const (a*b)).add ((Code.const a).mul .ident))
    (by rw [addZero,mulZero,addZero]) ?_
  intro i ih
  rw [addNext,mulNext,ih,mulNext,addAssoc]

theorem mulAssoc (a b : NN h) : ∀ c, a * b * c = a * (b * c) := by
  refine Code.ind ((Code.const (a*b)).mul .ident)
    ((Code.const a).mul ((Code.const b).mul .ident)) (by rw [mulZero,mulZero,mulZero]) ?_
  intro i ih
  rw [mulNext,ih,mulNext,mulAdd]

instance : CommSemiring (NN h) where
  add_assoc := addAssoc
  zero_add := zeroAdd
  add_zero := addZero
  add_comm := addComm
  nsmul := nsmulRec
  mul_assoc := mulAssoc
  one_mul a := (mulComm _ _).trans (mulOne a)
  mul_one := mulOne
  zero_mul a := (mulComm _ _).trans (mulZero a)
  mul_zero := mulZero
  left_distrib := mulAdd
  right_distrib a b c := by rw [mulComm,mulAdd,mulComm c a,mulComm c b]
  mul_comm := mulComm

theorem nonneg (a : NN h) : 0 ≤ a := fun _ t => (h.empty _ t).elim
theorem ne_zero {a : NN h} (ha : 0 < a) : a.val ≠ z := h.neZero (x := z) ha
theorem addStrict {a b : NN h} (ab : a < b) (c : NN h) : c + a < c + b :=
  h.sumLt c.nat a.nat b.nat ab (add c a) (add c b)
theorem mulStrict {a b c : NN h} (ab : a < b) (hc : 0 < c) : c * a < c * b :=
  h.prodLt c.nat (ne_zero hc) b.nat ab (mul c a) (mul c b)

instance : IsStrictOrderedRing (NN h) where
  add_le_add_left a b ab c := by
    rw [add_comm a,add_comm b]
    exact ab.eq_or_lt.elim (fun eq => by rw [eq]) (fun lt => (addStrict lt c).le)
  le_of_add_le_add_left a _ _ bc := le_of_not_gt (fun cb => (addStrict cb a).not_ge bc)
  zero_le_one := nonneg _
  exists_pair_ne := ⟨0,1,ne_of_lt (show (0 : NN h) < 1 from (step (0 : NN h) z).mpr (.inr rfl))⟩
  mul_lt_mul_of_pos_left _ hc _ _ ab := mulStrict ab hc
  mul_lt_mul_of_pos_right c hc a b ab := by rw [mul_comm a,mul_comm b]; exact mulStrict ab hc

theorem ratio {i j k l : NN h} :
    ratioLt w i.val j.val k.val l.val ↔ i * l < k * j := by
  constructor
  · rintro ⟨a,b,p,q,r⟩
    rw [h.prodUnique p (mul i l),h.prodUnique q (mul k j)] at r
    exact r
  · exact fun r => ⟨_,_,mul i l,mul k j,r⟩

theorem budget {i j k l m : NN h} :
    sumBound z w i.val j.val k.val l.val m.val ↔ i * m < (k+l) * j := by
  rw [add_mul]
  constructor
  · rintro ⟨a,b,c,d,p,q,r,s,t⟩
    rw [h.prodUnique q (mul k j),h.prodUnique r (mul l j)] at s
    rw [h.prodUnique p (mul i m),h.sumUnique s (add (k*j) (l*j))] at t
    exact t
  · exact fun r => ⟨_,_,_,_,mul i m,mul k j,mul l j,add (k*j) (l*j),r⟩

end NN
end
end IU842

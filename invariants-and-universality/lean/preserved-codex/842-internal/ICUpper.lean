import ICDichotomy

namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

namespace Q
variable {h : ZF z w}
theorem plusGrow (p : Q h) {d : Q h} (pd : 0 < d) : p < p+d := by
  exact lt_of_le_of_lt (Q.cancelZero p).1 (lt_of_le_of_lt (Q.flipSum p 0)
    (lt_of_lt_of_le (Q.plusLt pd (le_refl p)) (Q.flipSum d p)))
theorem rotate (a b c : Q h) : a+b+c ≤ a+c+b :=
  (regroup a b c).1.trans ((plusLe le_rfl (flipSum b c)).trans (regroup a c b).2)
end Q

namespace ZF
variable (h : ZF z w) {s t r : V}
include h

theorem cushion (cx : cut z w x) {p : Q h} (px : p.below x) :
    ∃ d : Q h, 0 < d ∧ (p+d).below x := by
  obtain ⟨q,qx,pq⟩ := h.upQ cx px
  obtain ⟨d,pd,le⟩ := Q.increment pq
  exact ⟨d,pd,h.lowerQ cx qx le⟩

theorem gridCeiling (cx : cut z w x) (d : Q h) (pd : 0 < d) :
    ∃ a : Q h, permits x a ∧ ¬(a+d).below x := by
  have : Nonempty V := ⟨z⟩
  by_contra no
  have bump (a : Q h) (pa : permits x a) : (a+d).below x := by
    by_contra bad; exact no ⟨a,pa,bad⟩
  have all := h.induct (fun i => i = z ∨ G x i d.d.val) (by fm) (.inl rfl) (by
    intro i j ni ij hyp
    let n : NN h := ⟨i,ni⟩
    have pn : permits x (Q.grid d.pos n) := hyp.imp_left (fun eq => NN.ext eq)
    have one : (1 : NN h) ≤ d.n := NN.nextLe ((Q.positive d).mp pd)
    have le := ((Q.gridLe d.pos _ _).mpr (add_le_add (le_refl n) one)).trans
      (Q.gridAdd d.pos n d.n).1
    rw [NN.addOne] at le
    have eq := h.uniqueSucc ij n.step
    subst j
    exact .inr (h.lowerQ cx (bump _ pn) le))
  obtain ⟨p,np⟩ := h.bound cx
  let n := (p.n * d.d).next
  have pos : 0 < n := lt_of_le_of_lt (NN.nonneg _) (NN.nextGt _)
  have le : p < Q.grid d.pos n :=
    (Q.compare _ _).mpr (lt_of_lt_of_le (NN.nextGt (p.n * d.d)) (show n ≤ n*p.d from
      h.prodLower n.nat p.d.nat (NN.ne_zero p.pos) (NN.mul n p.d)))
  exact np (h.downQ cx (q := Q.grid d.pos n) ((all _ n.nat).resolve_left (NN.ne_zero pos)) le)

theorem doubleBump (ct : cut z w t) {a b : Q h} (in' : (a+b).below t) :
    ∃ p q : Q h, a < p ∧ b < q ∧ (p+q).below t := by
  obtain ⟨d,pd,ab⟩ := h.cushion ct in'
  obtain ⟨c,pc,ac⟩ := h.cushion ct (h.lowerQ ct ab (Q.rotate a d b))
  exact ⟨a+d,b+c,Q.plusGrow a pd,Q.plusGrow b pc,
    h.lowerQ ct ac (Q.regroup _ _ _).2⟩

theorem upperOffers (cx : cut z w x) (cy : cut z w y) (ct : cut z w t)
    (add : plus z w x y r) (no : ¬sub t r) :
    ∃ a b p q : Q h, ¬ a.below x ∧ ¬b.below y ∧ a < p ∧ b < q ∧ (p+q).below t := by
  have ex : ∃ p : Q h, p.below t ∧ ¬p.below r := by
    by_contra bad
    exact no (h.compareCuts ct add.1 (fun p pt => by by_contra pr; exact bad ⟨p,pt,pr⟩))
  obtain ⟨p,pt,np⟩ := ex
  obtain ⟨d,pd,dp⟩ := h.cushion ct pt
  obtain ⟨e',pe,ep⟩ := h.cushion ct dp
  obtain ⟨i,ix,ni⟩ := h.gridCeiling cx d pd
  obtain ⟨j,jy,nj⟩ := h.gridCeiling cy e' pe
  have ij : i+j ≤ p := Q.le_of_not_lt (fun lt => np (h.budgetBound cx cy add ix jy lt))
  have le := ((Q.regroup (i+d) j e').2.trans (Q.plusLe (Q.rotate i d j) le_rfl)).trans
    (Q.plusLe (Q.plusLe ij (le_refl d)) (le_refl e'))
  obtain ⟨u,v,iu,jv,uv⟩ := h.doubleBump ct (h.lowerQ ct ep le)
  exact ⟨i+d,j+e',u,v,ni,nj,iu,jv,uv⟩
end ZF
end IU842

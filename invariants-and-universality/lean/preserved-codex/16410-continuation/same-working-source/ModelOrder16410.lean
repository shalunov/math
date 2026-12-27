import Peano16410
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {X : Type u} {C : M.Ctx X}
theorem DF.here1 : DF (bindC (bindC C)) (fun x => x.1.2) := (DF.here C).up
theorem DF.input1 : DF (bindC (singleC M)) (fun x => x.1) := (DF.input M).up
theorem DF.here2 : DF (bindC (bindC (bindC C))) (fun x => x.1.1.2) := (DF.here C).up.up
theorem DF.input2 : DF (bindC (bindC (singleC M))) (fun x => x.1.1) := (DF.input M).up.up
theorem DF.here3 : DF (bindC (bindC (bindC (bindC C)))) (fun x => x.1.1.1.2) := (DF.here C).up.up.up
theorem DF.input3 : DF (bindC (bindC (bindC (singleC M)))) (fun x => x.1.1.1) := (DF.input M).up.up.up
theorem DF.here4 : DF (bindC (bindC (bindC (bindC (bindC C))))) (fun x => x.1.1.1.1.2) := (DF.here C).up.up.up.up
theorem DF.input4 : DF (bindC (bindC (bindC (bindC (singleC M))))) (fun x => x.1.1.1.1) := (DF.input M).up.up.up.up
theorem DF.here5 : DF (bindC (bindC (bindC (bindC (bindC (bindC C)))))) (fun x => x.1.1.1.1.1.2) := (DF.here C).up.up.up.up.up
theorem DF.input5 : DF (bindC (bindC (bindC (bindC (bindC (singleC M)))))) (fun x => x.1.1.1.1.1) := (DF.input M).up.up.up.up.up
theorem DF.here6 : DF (bindC (bindC (bindC (bindC (bindC (bindC (bindC C))))))) (fun x => x.1.1.1.1.1.1.2) := (DF.here C).up.up.up.up.up.up
theorem DF.input6 : DF (bindC (bindC (bindC (bindC (bindC (bindC (singleC M))))))) (fun x => x.1.1.1.1.1.1) := (DF.input M).up.up.up.up.up.up
theorem DF.here7 : DF (bindC (bindC (bindC (bindC (bindC (bindC (bindC (bindC C)))))))) (fun x => x.1.1.1.1.1.1.1.2) := (DF.here C).up.up.up.up.up.up.up
theorem DF.input7 : DF (bindC (bindC (bindC (bindC (bindC (bindC (bindC (singleC M)))))))) (fun x => x.1.1.1.1.1.1.1) := (DF.input M).up.up.up.up.up.up.up
theorem DF.here8 : DF (bindC (bindC (bindC (bindC (bindC (bindC (bindC (bindC (bindC C))))))))) (fun x => x.1.1.1.1.1.1.1.1.2) := (DF.here C).up.up.up.up.up.up.up.up
theorem DF.input8 : DF (bindC (bindC (bindC (bindC (bindC (bindC (bindC (bindC (singleC M))))))))) (fun x => x.1.1.1.1.1.1.1.1) := (DF.input M).up.up.up.up.up.up.up.up
theorem DF.here9 : DF (bindC (bindC (bindC (bindC (bindC (bindC (bindC (bindC (bindC (bindC C)))))))))) (fun x => x.1.1.1.1.1.1.1.1.1.2) := (DF.here C).up.up.up.up.up.up.up.up.up
theorem DF.input9 : DF (bindC (bindC (bindC (bindC (bindC (bindC (bindC (bindC (bindC (singleC M)))))))))) (fun x => x.1.1.1.1.1.1.1.1.1) := (DF.input M).up.up.up.up.up.up.up.up.up
macro "pa16410" : tactic => `(tactic|
  with_reducible repeat first | assumption
                              | apply DP.eqN
                              | apply DP.ltN
                              | apply DP.leN
                              | apply DP.allN
                              | apply DP.exN
                              | apply DN.const
                              | apply DN.read
                              | apply DN.next
                              | apply DN.up
                              | apply DF.valN
                              | apply DP.mem
                              | apply DP.eq
                              | apply DP.atPair
                              | apply DP.equi
                              | apply DP.graph
                              | apply DP.product
                              | apply DP.both
                              | apply DP.either
                              | apply DP.iff
                              | apply DP.neg
                              | apply DP.imp
                              | apply DP.some
                              | apply DP.every
                              | apply DF.here
                              | apply DF.input
                              | apply DF.const
                              | apply DF.up
                              | apply DF.ordered
                              | apply DF.pair
                              | apply DF.succ
                              | apply DN.add
                              | apply DN.mul
                              | apply DF.here1
                              | apply DF.input1
                              | apply DF.here2
                              | apply DF.input2
                              | apply DF.here3
                              | apply DF.input3
                              | apply DF.here4
                              | apply DF.input4
                              | apply DF.here5
                              | apply DF.input5
                              | apply DF.here6
                              | apply DF.input6
                              | apply DF.here7
                              | apply DF.input7
                              | apply DF.here8
                              | apply DF.input8
                              | apply DF.here9
                              | apply DF.input9)
namespace N
theorem zeroA (a : N M) : 0 + a = a := by
  refine ind (P := fun i => 0+i=i) (by pa16410) (add0 _) ?_ a
  intro i ih; rw [addS,ih]
theorem succA (a b : N M) : a.next + b = (a+b).next := by
  refine ind (P := fun i => a.next+i=(a+i).next) (by pa16410) ?_ ?_ b
  · rw [add0,add0]
  · intro i ih; rw [addS,ih,addS]
theorem commA (a b : N M) : a + b = b+a := by
  refine ind (P := fun i => a+i=i+a) (by pa16410) ?_ ?_ b
  · rw [add0,zeroA]
  · intro i ih; rw [addS,succA,ih]
theorem assocA (a b c : N M) : a+b+c=a+(b+c) := by
  refine ind (P := fun i => a+b+i=a+(b+i)) (by pa16410) ?_ ?_ c
  · rw [add0,add0]
  · intro i ih; rw [addS,ih,addS,addS]

instance : AddCommMonoid (N M) where
  add_assoc := assocA
  add_comm := commA
  zero_add := zeroA
  add_zero := add0
  nsmul := nsmulRec

theorem zeroM (a : N M) : 0 * a = 0 := by
  refine ind (P := fun i => 0*i=0) (by pa16410) (mul0 _) ?_ a
  intro i ih; rw [mulS,ih,add_zero]
theorem succM (a b : N M) : a.next * b = a*b+b := by
  refine ind (P := fun i => a.next*i=a*i+i) (by pa16410) ?_ ?_ b
  · rw [mul0,mul0,add_zero]
  · intro i ih; rw [mulS,ih,mulS,addS,addS,add_right_comm]
theorem commM (a b : N M) : a * b = b*a := by
  refine ind (P := fun i => a*i=i*a) (by pa16410) ?_ ?_ b
  · rw [mul0,zeroM]
  · intro i ih; rw [mulS,succM,ih]
theorem dist (a b c : N M) : a*(b+c)=a*b+a*c := by
  refine ind (P := fun i => a*(b+i)=a*b+a*i) (by pa16410) ?_ ?_ c
  · rw [add_zero,mul0,add_zero]
  · intro i ih; rw [addS,mulS,ih,mulS,add_assoc]
theorem assocM (a b c : N M) : a*b*c=a*(b*c) := by
  refine ind (P := fun i => a*b*i=a*(b*i)) (by pa16410) ?_ ?_ c
  · rw [mul0,mul0,mul0]
  · intro i ih; rw [mulS,ih,mulS,dist]
theorem oneM (a : N M) : a*1=a := by
  change a * next 0 = a
  rw [mulS,mul0,zero_add]

instance : CommSemiring (N M) where
  mul_zero := mul0
  zero_mul := zeroM
  mul_one := oneM
  one_mul a := (commM _ _).trans (oneM a)
  mul_comm := commM
  mul_assoc := assocM
  left_distrib := dist
  right_distrib a b c := by rw [commM,dist,commM c a,commM c b]
  natCast := Nat.unaryCast

theorem inc (a b c : N M) : a+c < b+c ↔ a < b := by
  refine ind (P := fun i => a+i < b+i ↔ a < b) (by pa16410) ?_ ?_ c
  · rw [add_zero,add_zero]
  · intro i ih; rw [addS,addS,next_lt,ih]

theorem plus (a b c : N M) : a+c ≤ b+c ↔ a ≤ b :=
  not_lt.symm.trans ((not_congr (inc b a c)).trans not_lt)

theorem gap {a b : N M} (h : a ≤ b) : ∃ d, b=a+d := by
  refine ind (P := fun i => a ≤ i → ∃ d, i = a+d) (by pa16410) ?_ ?_ b h
  · intro t; exact ⟨0,by rw [add_zero,le_antisymm t a.nonneg]⟩
  · intro i ih p
    rcases p.eq_or_lt with e|e
    · exact ⟨0,by rw [add_zero,e]⟩
    · obtain ⟨d,rfl⟩ := ih (lt_next_iff.mp e)
      exact ⟨d.next,(addS a d).symm⟩

theorem step (a : N M) : a.next = a + 1 := by
  change a.next = a + next 0
  rw [addS,add_zero]

theorem low (a b : N M) : a ≤ a+b := by
  have p := (plus 0 b a).mpr b.nonneg
  rwa [zero_add,add_comm b a] at p

theorem byPos {a b c : N M} (ha : 0 < a) (h : b < c) : a*b < a*c := by
  obtain ⟨d,rfl⟩ := gap (next_le_iff.mpr h)
  rw [mul_add,mulS]
  apply lt_of_lt_of_le _ (low _ _)
  rw [add_comm]
  have t := (inc 0 a (a*b)).mpr ha
  rwa [zero_add] at t

instance : IsStrictOrderedRing (N M) where
  add_le_add_left a b h c := (plus a b c).mpr h
  le_of_add_le_add_left a b c h := (plus b c a).mp (by rwa [add_comm a b,add_comm a c] at h)
  zero_le_one := nonneg _
  exists_pair_ne := ⟨1,0,next_ne _⟩
  mul_lt_mul_of_pos_left := fun _ h _ _ e => byPos h e
  mul_lt_mul_of_pos_right := by
    intro c h a b e
    rw [mul_comm a,mul_comm b]
    exact byPos h e
end N
end IU16410.ZFCModel

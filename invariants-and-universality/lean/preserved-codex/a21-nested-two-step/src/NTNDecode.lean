import NTNBand

/-! Reading actual quotient and individual labels from a substituted block. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Sizes
open Symbolic Feldman
variable (S : Sizes)

theorem see_full {t : ℕ} (ht : 0 < t) {u v : Fin 2} {a c : S.Key}
    {y z : Fin S.B} {j l : Fin S.J} {b d : Fin 2}
    (he : ∀ i : S.time t, S.band u a y j b i = S.band v c z l d i) :
    u = v ∧ (a = c ∧ y = z) ∧ j = l ∧ b = d := by
  let k : Fin (4*S.X) := ⟨0,Nat.mul_pos (by decide) S.Xpos⟩
  have hh (x : Fin (span S.old S.N t)) :
      pattern (S.fineRank u a y j b k) x = pattern (S.fineRank v c z l d k) x := by
    have h := congrArg Prod.snd (he ((S.splitTime t).symm (k,x)))
    simp only [band,lower,Equiv.apply_symm_apply] at h
    exact h
  have h : S.fineRank u a y j b k = S.fineRank v c z l d k :=
    distinguish (s := S.old) (by unfold old;have := S.many;omega) ht false false
      (fun i i' hi => (hh i).symm.trans (hi.trans (hh i')))
  obtain ⟨hu,ha,hj,hb,_⟩ := S.fine_fresh h
  exact ⟨hu,ha,hj,hb⟩

def expandPos (k : Fin 4) (x : Fin (span S.V S.M 1)) : Fin (4*S.X) :=
  finProdFinEquiv (k,x.cast (mul_one S.X))

theorem expand_rev (k : Fin 4) (x : Fin (span S.V S.M 1)) :
    (S.expandPos k x).rev = S.expandPos k.rev x.rev := by
  rw [expandPos,expandPos,rev_pair]
  exact congrArg (fun z => finProdFinEquiv (k.rev,z)) (Fin.cast_rev x (mul_one S.X)).symm

theorem plain_at (u : Fin 2) (a : Fin S.K) (j : Fin S.J) (b : Fin 2)
    (k : Fin 4) (x : Fin (span S.V S.M 1)) :
    (S.plain u a j b (S.expandPos k x)).2 = pattern (S.coarseRank u a j b k) x := by
  let y := x.cast (mul_one S.X)
  have h₁ : (S.expandPos k x).divNat = k :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (k,y))
  have h₂ : (S.expandPos k x).modNat = y :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (k,y))
  rw [plain,h₁,h₂]
  rfl

def observed (u : Fin 2) (a : S.Key) (j : Fin S.J) (b : Fin 2) (k : Fin 4) :=
  S.coarseRank u a.2 (order (turn a.1) j) (order (turn a.1) b) (order (turn a.1) k)

theorem observe (u : Fin 2) (a : S.Key) (j : Fin S.J) (b : Fin 2)
    (k : Fin 4) (x : Fin (span S.V S.M 1)) :
    (S.coarse u a j b (S.expandPos k x)).2 =
      pattern (S.observed u a j b k) (order (turn a.1) x) := by
  unfold observed coarse
  cases h : turn a.1
  · exact S.plain_at _ _ _ _ _ _
  · rw [ite_eq_left rfl,expand_rev]
    exact S.plain_at _ _ _ _ _ _

theorem read_coarse {a c : S.Key} {u j b} (h :
    ∀ i, S.coarse u a j b i = S.coarse u c j b i) : a = c := by
  have h' (x : Fin (span S.V S.M 1)) :=
    congrArg Prod.snd (h (S.expandPos 0 x))
  simp only [observe] at h'
  have hr : S.observed u a j b 0 = S.observed u c j b 0 :=
    distinguish (le_trans (by decide : 2 ≤ 8) S.many) (by decide : 0 < 1)
      (turn a.1) (turn c.1) (fun i l hi => (h' i).symm.trans (hi.trans (h' l)))
  obtain ⟨_,hs,_,_,hk⟩ := S.coarse_fresh hr
  refine Prod.ext ?_ hs
  exact (by decide : ∀ x y : Fin 2, order (turn x) (0 : Fin 4) = order (turn y) 0 → x = y) _ _ hk

theorem see_class {t : ℕ} (ht : 0 < t) {u : Fin 2} {a c : S.Key}
    {y z : Fin S.B} {j : Fin S.J} {b : Fin 2}
    (he : ∀ i : S.time t, (S.band u a y j b i).1 = (S.band u c z j b i).1) : a = c := by
  apply S.read_coarse (u := u) (j := j) (b := b)
  intro i
  let x : Fin (S.Y*t) := ⟨0,Nat.mul_pos S.Ypos ht⟩
  have h := he ((S.splitTime t).symm (i,x))
  simp only [band,lower,Equiv.apply_symm_apply] at h
  exact h

end ToralAbC.Nested.Sizes

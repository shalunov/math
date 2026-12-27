import DouchaSimpleGood16410

/-! Coded adjacent transfer of the true word and scan tables, not an
arbitrary jump between two good states. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 46000000
set_option maxRecDepth 17000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def RawRowPatch (M : ZFCModel.{0}) (mul n i j a ai w w' : M.obj) : Prop :=
  ∀ k x y, M.mem k n → M.atPair w k x → M.atPair w' k y →
    ((k = i ∧ MulValues M mul x ai y) ∨
     (k = j ∧ MulValues M mul a x y) ∨ (k ≠ i ∧ k ≠ j ∧ y = x))

theorem dRawRowPatch (M : ZFCModel.{0}) (mul n i j a ai w w' : Nat) :
    M.D (fun e => RawRowPatch M (e mul) (e n) (e i) (e j) (e a) (e ai) (e w) (e w')) := by
  unfold RawRowPatch
  iterate 3 apply D.every
  exact (D.atom M 2 (n+3)).imp ((D.atPair M (w+3) 2 1).imp ((D.atPair M (w'+3) 2 0).imp
    (((D.equal M 2 (i+3)).both (dMulValues M (mul+3) 1 (ai+3) 0)).either
    (((D.equal M 2 (j+3)).both (dMulValues M (mul+3) (a+3) 1 0)).either
    ((D.equal M 2 (i+3)).neg.both ((D.equal M 2 (j+3)).neg.both (D.equal M 0 1)))))))

def RawScanPatch (M : ZFCModel.{0}) (mul top cut ai w w' : M.obj) : Prop :=
  ∀ k x y, M.mem k top → M.atPair w k x → M.atPair w' k y →
    ((k = cut ∧ MulValues M mul x ai y) ∨ (k ≠ cut ∧ y = x))

theorem dRawScanPatch (M : ZFCModel.{0}) (mul top cut ai w w' : Nat) :
    M.D (fun e => RawScanPatch M (e mul) (e top) (e cut) (e ai) (e w) (e w')) := by
  unfold RawScanPatch
  iterate 3 apply D.every
  exact (D.atom M 2 (top+3)).imp ((D.atPair M (w+3) 2 1).imp ((D.atPair M (w'+3) 2 0).imp
    (((D.equal M 2 (cut+3)).both (dMulValues M (mul+3) 1 (ai+3) 0)).either
      ((D.equal M 2 (cut+3)).neg.both (D.equal M 0 1)))))

theorem raw_residue_patches {U : GroupCode M}
    {n i a w p w' p' : M.obj}
    (aU : M.mem a U.carrier) (W : M.Map w n U.carrier) (S : WordScan U w n p)
    (P : RightWordPatch M U n i a w p w' p') :
    RawRowPatch M U.mul n i (M.succ i) a (U.inverse a) w w' ∧
    RawScanPatch M U.mul (M.succ n) (M.succ i) (U.inverse a) p p' := by
  classical
  constructor
  · intro k x y kn tx ty
    rw [← map_at W tx,← map_at P.word ty]
    by_cases e : k = i
    · subst k
      exact .inl ⟨rfl,(mul_values_iff U (W.2 _ kn).1 (inverse_mem U aU)).mpr P.rowHere.symm⟩
    · by_cases j : k = M.succ i
      · subst k
        exact .inr (.inl ⟨rfl,(mul_values_iff U aU (W.2 _ kn).1).mpr P.rowAfter.symm⟩)
      · exact .inr (.inr ⟨e,j,P.rest _ kn e j⟩)
  · intro k x y kn tx ty
    rw [← map_at S.map tx,← map_at P.newScan.map ty]
    by_cases e : k = M.succ i
    · subst k
      exact .inl ⟨rfl,(mul_values_iff U (S.map.2 _ kn).1 (inverse_mem U aU)).mpr P.cutHere.symm⟩
    · exact .inr ⟨e,P.otherCut _ kn e⟩

def RawSimpleAction (M : ZFCModel.{0})
    (N n top mul inv baseInv ranks rights id key finish : M.obj) : Prop :=
  ∃ step state l r p q v l' r' p' q' v' row i j a ai,
    key = M.ordered step state ∧
    RawPackState M state l r p q v ∧ RawPackState M finish l' r' p' q' v' ∧
    M.atPair ranks step row ∧ j = M.succ i ∧ M.atPair inv a ai ∧
    ((M.mem row rights ∧ row = i ∧ M.atPair r row a) ∨
     (¬M.mem row rights ∧ row = j ∧ ∃ x, M.atPair r row x ∧ M.atPair baseInv x a)) ∧
    RawRowPatch M mul n i j a ai l l' ∧ RawRowPatch M mul n i j a ai r r' ∧
    RawScanPatch M mul top j ai p p' ∧ RawScanPatch M mul top j ai q q' ∧
    RawReadback M N v v' ∧ M.atPair r' row id

theorem dRawSimpleAction (M : ZFCModel.{0})
    (N n top mul inv baseInv ranks rights id key finish : Nat) :
    M.D (fun e => RawSimpleAction M (e N) (e n) (e top) (e mul) (e inv) (e baseInv) (e ranks)
      (e rights) (e id) (e key) (e finish)) := by
  unfold RawSimpleAction
  iterate 17 apply D.some
  exact (D.orderedEq M (key+17) 16 15).both
    ((dRawPackState M 15 14 13 12 11 10).both ((dRawPackState M (finish+17) 9 8 7 6 5).both
    ((D.atPair M (ranks+17) 16 4).both ((D.succEq M 2 3).both ((D.atPair M (inv+17) 1 0).both
    ((((D.atom M 4 (rights+17)).both ((D.equal M 4 3).both (D.atPair M 13 4 1))).either
      ((D.atom M 4 (rights+17)).neg.both ((D.equal M 4 2).both
        (D.some ((D.atPair M 14 5 0).both (D.atPair M (baseInv+18) 0 2)))))).both
    ((dRawRowPatch M (mul+17) (n+17) 3 2 1 0 14 9).both
    ((dRawRowPatch M (mul+17) (n+17) 3 2 1 0 13 8).both
    ((dRawScanPatch M (mul+17) (top+17) 2 0 12 7).both ((dRawScanPatch M (mul+17) (top+17) 2 0 11 6).both
    ((dRawReadback M (N+17) 10 5).both (D.atPair M 8 4 (id+17)))))))))))))

theorem simple_action_graph (M : ZFCModel.{0}) (Box count N n mul inv baseInv ranks rights id : M.obj) :
    ∃ Keys Edge, M.Product count Box Keys ∧
      M.Rel Keys Box Edge (RawSimpleAction M N n (M.succ n) mul inv baseInv ranks rights id) := by
  obtain ⟨Keys,P⟩ := M.cartesian count Box
  let params := push N (push n (push (M.succ n) (push mul (push inv (push baseInv (push ranks (push rights (M.env id))))))))
  obtain ⟨Edge,E⟩ := M.relate Keys Box params
    (fun s => RawSimpleAction M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 0) (s 1))
    (dRawSimpleAction M 5 6 7 8 9 10 11 12 13 0 1)
  exact ⟨Keys,Edge,P,E⟩

end IU16410.DouchaMixed

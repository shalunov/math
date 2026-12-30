import IU13BNativeRule5ScopedGrammar

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 8000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

def Valid (V : ZFCModel.{0})
    (_U Low Small Ω Zero One e : V.obj) : Prop :=
  (∃ X, V.mem X Low ∧ (∀ i, V.mem i Ω → (∃ x, V.mem x Low ∧ (V.sub x X ∧ ReadValue V Low Small Zero One e
  i x))))

theorem Valid_code (Low Small Ω Zero One e : Nat) :
    codesIn (fun V U r => Valid V U
      (r Low) (r Small) (r Ω) (r Zero) (r One) (r e)) := by
  exact changeCode
     (ciBex Low (ciBall (Ω+1) (ciBex (Low+2) (ciAnd (ciSub 0 2) (value_code (Low+3) (Small+3) (Zero+3)
     (One+3) (e+3) 1 0)))))
    (fun _ _ _ => Iff.rfl)

def StackShift (V : ZFCModel.{0})
    (U Low Small Ω Zero One e f x : V.obj) : Prop :=
  (ReadValue V Low Small Zero One f Zero x ∧ (∀ i, V.mem i Ω → (∀ j, V.mem j Ω → (∀ y, V.mem y Low →
  (ScopedNext V U i j → (ReadValue V Low Small Zero One e i y → ReadValue V Low Small Zero One f j y))))))

theorem StackShift_code (Low Small Ω Zero One e f x : Nat) :
    codesIn (fun V U r => StackShift V U
      (r Low) (r Small) (r Ω) (r Zero) (r One) (r e) (r f) (r x)) := by
  exact changeCode
     (ciAnd (value_code Low Small Zero One f Zero x) (ciBall Ω (ciBall (Ω+1) (ciBall (Low+2) (ciImp
     (scopedNextCode 2 1) (ciImp (value_code (Low+3) (Small+3) (Zero+3) (One+3) (e+3) 2 0) (value_code
     (Low+3) (Small+3) (Zero+3) (One+3) (f+3) 1 0)))))))
    (fun _ _ _ => Iff.rfl)

def Resolve (V : ZFCModel.{0})
    (_U Low Small Ω Zero One Var namedδ δ m e t x : V.obj) : Prop :=
  ((∃ j, V.mem j Ω ∧ (V.atPair Var t j ∧ ReadValue V Low Small Zero One e j x)) ∨ (V.atPair m t x ∨ (t =
  namedδ ∧ x = δ)))

theorem Resolve_code (Low Small Ω Zero One Var namedδ δ m e t x : Nat) :
    codesIn (fun V U r => Resolve V U
      (r Low) (r Small) (r Ω) (r Zero) (r One) (r Var) (r namedδ) (r δ) (r m) (r e) (r t) (r x)) := by
  exact changeCode
     (ciOr (ciBex Ω (ciAnd (ciEntry (Var+1) (t+1) 0) (value_code (Low+1) (Small+1) (Zero+1) (One+1) (e+1)
     0 (x+1)))) (ciOr (ciEntry m t x) (ciAnd (ciEq t namedδ) (ciEq x δ))))
    (fun _ _ _ => Iff.rfl)

def PackedAtomic (V : ZFCModel.{0})
    (U Low Small Ω Zero One Two Three Four Par Var namedδ δ m e c : V.obj) : Prop :=
  ((∃ u, V.mem u Ω ∧ (∃ v, V.mem v Ω ∧ (∃ x, V.mem x Low ∧ (∃ y, V.mem y Low ∧ (OperandAt V U c Zero u ∧
  (OperandAt V U c One v ∧ (Resolve V U Low Small Ω Zero One Var namedδ δ m e u x ∧ (Resolve V U Low Small
  Ω Zero One Var namedδ δ m e v y ∧ x = y)))))))) ∨ ((∃ u, V.mem u Ω ∧ (∃ v, V.mem v Ω ∧ (∃ x, V.mem x Low
  ∧ (∃ y, V.mem y Low ∧ (OperandAt V U c Two u ∧ (OperandAt V U c Three v ∧ (Resolve V U Low Small Ω Zero
  One Var namedδ δ m e u x ∧ (Resolve V U Low Small Ω Zero One Var namedδ δ m e v y ∧ V.mem x y)))))))) ∨
  (∃ u, V.mem u Ω ∧ (∃ x, V.mem x Low ∧ (OperandAt V U c Four u ∧ (Resolve V U Low Small Ω Zero One Var
  namedδ δ m e u x ∧ V.mem x Par))))))

theorem PackedAtomic_code (Low Small Ω Zero One Two Three Four Par Var namedδ δ m e c : Nat) :
    codesIn (fun V U r => PackedAtomic V U
      (r Low) (r Small) (r Ω) (r Zero) (r One) (r Two) (r Three) (r Four) (r Par) (r Var) (r namedδ) (r δ)
      (r m) (r e) (r c)) := by
  exact changeCode
     (ciOr (ciBex Ω (ciBex (Ω+1) (ciBex (Low+2) (ciBex (Low+3) (ciAnd (OperandAt_code (c+4) (Zero+4) 3)
     (ciAnd (OperandAt_code (c+4) (One+4) 2) (ciAnd (Resolve_code (Low+4) (Small+4) (Ω+4) (Zero+4) (One+4)
     (Var+4) (namedδ+4) (δ+4) (m+4) (e+4) 3 1) (ciAnd (Resolve_code (Low+4) (Small+4) (Ω+4) (Zero+4)
     (One+4) (Var+4) (namedδ+4) (δ+4) (m+4) (e+4) 2 0) (ciEq 1 0))))))))) (ciOr (ciBex Ω (ciBex (Ω+1)
     (ciBex (Low+2) (ciBex (Low+3) (ciAnd (OperandAt_code (c+4) (Two+4) 3) (ciAnd (OperandAt_code (c+4)
     (Three+4) 2) (ciAnd (Resolve_code (Low+4) (Small+4) (Ω+4) (Zero+4) (One+4) (Var+4) (namedδ+4) (δ+4)
     (m+4) (e+4) 3 1) (ciAnd (Resolve_code (Low+4) (Small+4) (Ω+4) (Zero+4) (One+4) (Var+4) (namedδ+4)
     (δ+4) (m+4) (e+4) 2 0) (ciMem 1 0))))))))) (ciBex Ω (ciBex (Low+1) (ciAnd (OperandAt_code (c+2)
     (Four+2) 1) (ciAnd (Resolve_code (Low+2) (Small+2) (Ω+2) (Zero+2) (One+2) (Var+2) (namedδ+2) (δ+2)
     (m+2) (e+2) 1 0) (ciMem 0 (Par+2))))))))
    (fun _ _ _ => Iff.rfl)

def PackedImp (V : ZFCModel.{0})
    (U Small Zero One Five Six Raw m e c S : V.obj) : Prop :=
  (∃ b, V.mem b Raw ∧ (∃ d, V.mem d Raw ∧ (∃ x, V.mem x Small ∧ (∃ y, V.mem y Small ∧ (ChildAt V U c Five
  b ∧ (ChildAt V U c Six d ∧ (x = V.ordered b m ∧ (y = V.ordered d m ∧ (ScopedTaggedRead V Small Zero One
  S x e → ScopedTaggedRead V Small Zero One S y e)))))))))

theorem PackedImp_code (Small Zero One Five Six Raw m e c S : Nat) :
    codesIn (fun V U r => PackedImp V U
      (r Small) (r Zero) (r One) (r Five) (r Six) (r Raw) (r m) (r e) (r c) (r S)) := by
  exact changeCode
     (ciBex Raw (ciBex (Raw+1) (ciBex (Small+2) (ciBex (Small+3) (ciAnd (ChildAt_code (c+4) (Five+4) 3)
     (ciAnd (ChildAt_code (c+4) (Six+4) 2) (ciAnd (ciOrdered 1 3 (m+4)) (ciAnd (ciOrdered 0 2 (m+4))
     (ciImp (tagged_read_formula (Small+4) (Zero+4) (One+4) (S+4) 1 (e+4)) (tagged_read_formula (Small+4)
     (Zero+4) (One+4) (S+4) 0 (e+4)))))))))))
    (fun _ _ _ => Iff.rfl)

def PackedAll (V : ZFCModel.{0})
    (U Low Small Ω Zero One Seven Raw m e c S : V.obj) : Prop :=
  (∃ d, V.mem d Raw ∧ (∃ y, V.mem y Small ∧ (ChildAt V U c Seven d ∧ (y = V.ordered d m ∧ (∀ x, V.mem x
  Low → (∃ f, V.mem f Low ∧ (Valid V U Low Small Ω Zero One f ∧ (StackShift V U Low Small Ω Zero One e f x
  ∧ ScopedTaggedRead V Small Zero One S y f))))))))

theorem PackedAll_code (Low Small Ω Zero One Seven Raw m e c S : Nat) :
    codesIn (fun V U r => PackedAll V U
      (r Low) (r Small) (r Ω) (r Zero) (r One) (r Seven) (r Raw) (r m) (r e) (r c) (r S)) := by
  exact changeCode
     (ciBex Raw (ciBex (Small+1) (ciAnd (ChildAt_code (c+2) (Seven+2) 1) (ciAnd (ciOrdered 0 1 (m+2))
     (ciBall (Low+2) (ciBex (Low+3) (ciAnd (Valid_code (Low+4) (Small+4) (Ω+4) (Zero+4) (One+4) 0) (ciAnd
     (StackShift_code (Low+4) (Small+4) (Ω+4) (Zero+4) (One+4) (e+4) 0 1) (tagged_read_formula (Small+4)
     (Zero+4) (One+4) (S+4) 2 0)))))))))
    (fun _ _ _ => Iff.rfl)

/-- All raw child formulas retain the identical dictionary. Quantifiers range over the actual lower rank. The table is coded by a subset of that rank. -/
def PackedFrame (V : ZFCModel.{0})
    (U Low Small Ω Zero One Two Three Four Five Six Seven Par Var namedδ δ Raw EncName t Vt S : V.obj) : Prop :=
  (∀ c, V.mem c Raw → (∀ m, V.mem m U → (∀ e, V.mem e Low → (CanonicalName V U Ω Low EncName t Vt m →
  (Valid V U Low Small Ω Zero One e → (∃ p, V.mem p Small ∧ (p = V.ordered c m ∧ (ScopedTaggedRead V Small
  Zero One S p e ↔ (PackedAtomic V U Low Small Ω Zero One Two Three Four Par Var namedδ δ m e c ∨
  (PackedImp V U Small Zero One Five Six Raw m e c S ∨ PackedAll V U Low Small Ω Zero One Seven Raw m e c
  S))))))))))

theorem PackedFrame_code (Low Small Ω Zero One Two Three Four Five Six Seven Par Var namedδ δ Raw EncName t Vt S : Nat) :
    codesIn (fun V U r => PackedFrame V U
      (r Low) (r Small) (r Ω) (r Zero) (r One) (r Two) (r Three) (r Four) (r Five) (r Six) (r Seven) (r
      Par) (r Var) (r namedδ) (r δ) (r Raw) (r EncName) (r t) (r Vt) (r S)) := by
  exact changeCode
     (ciBall Raw (ciAll (ciBall (Low+2) (ciImp (CanonicalName_code (Ω+3) (Low+3) (EncName+3) (t+3) (Vt+3)
     1) (ciImp (Valid_code (Low+3) (Small+3) (Ω+3) (Zero+3) (One+3) 0) (ciBex (Small+3) (ciAnd (ciOrdered
     0 3 2) (ciIff (tagged_read_formula (Small+4) (Zero+4) (One+4) (S+4) 0 1) (ciOr (PackedAtomic_code
     (Low+4) (Small+4) (Ω+4) (Zero+4) (One+4) (Two+4) (Three+4) (Four+4) (Par+4) (Var+4) (namedδ+4) (δ+4)
     2 1 3) (ciOr (PackedImp_code (Small+4) (Zero+4) (One+4) (Five+4) (Six+4) (Raw+4) 2 1 3 (S+4))
     (PackedAll_code (Low+4) (Small+4) (Ω+4) (Zero+4) (One+4) (Seven+4) (Raw+4) 2 1 3 (S+4))))))))))))
    (fun _ _ _ => Iff.rfl)

end IU13B1.RankClock.Rule5.Scope

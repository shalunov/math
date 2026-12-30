import IU13BNativeRule5ScopedPacket

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 8000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

def BoundOrdinal (V : ZFCModel.{0})
    (_U b : V.obj) : Prop :=
  ((∀ x, V.mem x b → V.sub x b) ∧ ((∀ x, V.mem x b → (∀ y, V.mem y x → V.sub y x)) ∧ (∀ x, V.mem x b → (∀
  y, V.mem y b → (x = y ∨ (V.mem x y ∨ V.mem y x))))))

theorem BoundOrdinal_code (b : Nat) :
    codesIn (fun V U r => BoundOrdinal V U
      (r b)) := by
  exact changeCode
     (ciAnd (ciBall b (ciSub 0 (b+1))) (ciAnd (ciBall b (ciBall 0 (ciSub 0 1))) (ciBall b (ciBall (b+1)
     (ciOr (ciEq 1 0) (ciOr (ciMem 1 0) (ciMem 0 1)))))))
    (fun _ _ _ => Iff.rfl)

def LowerUniverse (V : ZFCModel.{0})
    (U Low β : V.obj) : Prop :=
  (BaseRank V U Low β ∧ (BoundOrdinal V U β ∧ (∀ y, V.mem y U → (BoundOrdinal V U y → (y = β ∨ V.mem y
  β)))))

theorem LowerUniverse_code (Low β : Nat) :
    codesIn (fun V U r => LowerUniverse V U
      (r Low) (r β)) := by
  exact changeCode
     (ciAnd (BaseRank_code Low β) (ciAnd (BoundOrdinal_code β) (ciAll (ciImp (BoundOrdinal_code 0) (ciOr
     (ciEq 0 (β+1)) (ciMem 0 (β+1)))))))
    (fun _ _ _ => Iff.rfl)

def Retained (V : ZFCModel.{0})
    (U Stamp Zero One t j x : V.obj) : Prop :=
  ((∃ y, V.mem y U ∧ V.mem x y) ∧ (∀ z, V.mem z U → ((∃ y, V.mem y U ∧ V.mem z y) → (V.mem z x ↔
  ScopedTaggedRead V Stamp Zero One t j z))))

theorem Retained_code (Stamp Zero One t j x : Nat) :
    codesIn (fun V U r => Retained V U
      (r Stamp) (r Zero) (r One) (r t) (r j) (r x)) := by
  exact changeCode
     (ciAnd (ciSome (ciMem (x+1) 0)) (ciAll (ciImp (ciSome (ciMem 1 0)) (ciIff (ciMem 0 (x+1))
     (tagged_read_formula (Stamp+1) (Zero+1) (One+1) (t+1) (j+1) 0)))))
    (fun _ _ _ => Iff.rfl)

/-- The quantified t is a compressed version of the retained assignment. Its q prefix is tested separately against the actual upper slots. No assignment graph is required in the moving rank. -/
def BoundMove (V : ZFCModel.{0})
    (U Ω Zero One Par Var Stamp t q K PowerP Child Masks EncName namedδ δ : V.obj) : Prop :=
  (∃ Low, V.mem Low U ∧ (∃ β, V.mem β U ∧ (LowerUniverse V U Low β ∧ (V.mem t Low ∧ (Valid V U Low Stamp Ω
  Zero One t ∧ ((∀ j, V.mem j Ω → ((¬ V.mem j q) → ReadValue V Low Stamp Zero One t j Zero)) ∧ (∀ i, V.mem
  i δ → (∃ α, V.mem α U ∧ (∃ E, V.mem E U ∧ (∃ Small, V.mem Small U ∧ (∃ e, V.mem e Low ∧ (V.mem i α ∧
  (V.mem α δ ∧ (ScopedDeltaInside V U δ E ∧ (RankInaccessibleAt V U α ∧ (SamePackedStack V U Low Ω Zero
  One Stamp t Small e ∧ CanonicalAt V U Low Ω Par Var β i q e K α E PowerP Child Masks EncName namedδ δ
  Small Zero One))))))))))))))))

theorem BoundMove_code (Ω Zero One Par Var Stamp t q K PowerP Child Masks EncName namedδ δ : Nat) :
    codesIn (fun V U r => BoundMove V U
      (r Ω) (r Zero) (r One) (r Par) (r Var) (r Stamp) (r t) (r q) (r K) (r PowerP) (r Child) (r Masks) (r
      EncName) (r namedδ) (r δ)) := by
  exact changeCode
     (ciSome (ciSome (ciAnd (LowerUniverse_code 1 0) (ciAnd (ciMem (t+2) 1) (ciAnd (Valid_code 1 (Stamp+2)
     (Ω+2) (Zero+2) (One+2) (t+2)) (ciAnd (ciBall (Ω+2) (ciImp (ciNot (ciMem 0 (q+3))) (value_code 2
     (Stamp+3) (Zero+3) (One+3) (t+3) 0 (Zero+3)))) (ciBall (δ+2) (ciSome (ciSome (ciSome (ciBex 5 (ciAnd
     (ciMem 4 3) (ciAnd (ciMem 3 (δ+7)) (ciAnd (native_scoped_delta_inside_code (δ+7) 2) (ciAnd
     (native_rank_inaccessible_code 3) (ciAnd (SamePackedStack_code 6 (Ω+7) (Zero+7) (One+7) (Stamp+7)
     (t+7) 1 0) (CanonicalAt_code 6 (Ω+7) (Par+7) (Var+7) 5 4 (q+7) 0 (K+7) 3 2 (PowerP+7) (Child+7)
     (Masks+7) (EncName+7) (namedδ+7) (δ+7) 1 (Zero+7) (One+7))))))))))))))))))
    (fun _ _ _ => Iff.rfl)

end IU13B1.RankClock.Rule5.Scope

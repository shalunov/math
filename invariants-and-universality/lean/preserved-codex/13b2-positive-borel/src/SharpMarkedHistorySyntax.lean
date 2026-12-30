import SharpMarkedNewDefAbsolute
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 36000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I : V.obj → Prop}

/-- The slots 2 and above of s carry the actual fixed grammar, mark and base parameters. -/
def sharpNewStepIndices (u w k : Nat) : Nat → Nat
  | 0 => w | 1 => u | n+2 => n+k

def sharpFNewSuccAt (u w k : Nat) : Formula :=
  sharpRename (sharpNewStepIndices u w k) sharpFNewBaseStep

def sharpFNewHistoryRule (a F x k : Nat) : Formula :=
  sharpFAnd
    (.all (.all (.imp (.mem 1 (a+2)) (.imp (sharpBSucc (a+2) 1).compile
      (.imp (sharpBAtPair (F+2) 1 0).compile (sharpFNewSuccAt 0 (x+2) (k+2)))))))
    (.imp (sharpFNot (sharpFEx (sharpFAnd (.mem 0 (a+1)) (sharpBSucc (a+1) 0).compile)))
      (.all (sharpFIff (.mem 0 (x+1))
        (sharpFEx (sharpFEx (sharpFAnd (.mem 1 (a+3))
          (sharpFAnd (sharpBAtPair (F+3) 1 0).compile (.mem 2 0))))))))

def sharpFNewHistory : Formula :=
  sharpFEx (sharpFEx (sharpFAnd (sharpBSucc 1 3).compile
    (sharpFAnd (sharpBMap 2 1 0).compile
      (.all (.all (.imp (sharpBAtPair 4 1 0).compile (sharpFNewHistoryRule 1 4 0 6)))))))

theorem sharp_class_iff {X : Type} (r : X → X → Prop) (C : X → Prop)
    (s : Nat → X) (a b : Formula) :
    sharpClassSat r C s (sharpFIff a b) ↔ (sharpClassSat r C s a ↔ sharpClassSat r C s b) :=
  (sharp_sat_and_class r C s _ _).trans ⟨fun ⟨f,g⟩ => ⟨f,g⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem sharp_inner_env_push {s : Nat → V.obj} (hs : ∀ i, I (s i))
    {x : V.obj} (hx : I x) : ∀ i, I (push x s i) := by
  intro i
  cases i with | zero => exact hx | succ i => exact hs i

theorem sharp_inner_graph_fields (Z : SharpActualInnerZF V I) {F x y : V.obj}
    (fc : I F) (h : V.atPair F x y) : I x ∧ I y := by
  have t := Z.transitive _ _ fc h
  have f : I (V.singleton x) := Z.transitive _ _ t ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have g : I (V.pair x y) := Z.transitive _ _ t ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact ⟨Z.transitive _ _ f ((V.laws.pair_spec _ _ _).mpr (.inl rfl)),
    Z.transitive _ _ g ((V.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

end IU13B2.Dyadic.InternalTree.Loom

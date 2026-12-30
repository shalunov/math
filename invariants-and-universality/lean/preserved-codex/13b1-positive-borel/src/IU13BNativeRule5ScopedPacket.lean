import IU13BNativeRule5ScopedTruth
import IU13BNativeRule5ScopedElementary

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 8000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

def BaseRank (V : ZFCModel.{0})
    (U Low largest : V.obj) : Prop :=
  ((∀ x, V.mem x U → (V.mem x Low ↔ (∃ y, V.mem y U ∧ V.mem x y))) ∧ ((∀ x, V.mem x U → (V.mem x largest →
  V.mem x Low)) ∧ (¬ V.mem largest Low)))

theorem BaseRank_code (Low largest : Nat) :
    codesIn (fun V U r => BaseRank V U
      (r Low) (r largest)) := by
  exact changeCode
     (ciAnd (ciAll (ciIff (ciMem 0 (Low+1)) (ciSome (ciMem 1 0)))) (ciAnd (ciAll (ciImp (ciMem 0
     (largest+1)) (ciMem 0 (Low+1)))) (ciNot (ciMem largest Low))))
    (fun _ _ _ => Iff.rfl)

def Numerals (V : ZFCModel.{0})
    (U Zero One Two Three Four Five Six Seven : V.obj) : Prop :=
  ((∀ x, V.mem x Zero → (¬ x = x)) ∧ (ScopedNext V U Zero One ∧ (ScopedNext V U One Two ∧ (ScopedNext V U
  Two Three ∧ (ScopedNext V U Three Four ∧ (ScopedNext V U Four Five ∧ (ScopedNext V U Five Six ∧
  ScopedNext V U Six Seven)))))))

theorem Numerals_code (Zero One Two Three Four Five Six Seven : Nat) :
    codesIn (fun V U r => Numerals V U
      (r Zero) (r One) (r Two) (r Three) (r Four) (r Five) (r Six) (r Seven)) := by
  exact changeCode
     (ciAnd (ciBall Zero (ciNot (ciEq 0 0))) (ciAnd (scopedNextCode Zero One) (ciAnd (scopedNextCode One
     Two) (ciAnd (scopedNextCode Two Three) (ciAnd (scopedNextCode Three Four) (ciAnd (scopedNextCode Four
     Five) (ciAnd (scopedNextCode Five Six) (scopedNextCode Six Seven))))))))
    (fun _ _ _ => Iff.rfl)

def RankedRows (V : ZFCModel.{0})
    (U Low Small Ω Zero One Two Three Four Five Six Seven Par Var namedδ δ Raw F EncName q e S t Vt C B : V.obj) : Prop :=
  (PackedFrame V U Low Small Ω Zero One Two Three Four Five Six Seven Par Var namedδ δ Raw EncName t Vt S
  ∧ (Packets V U Ω Low EncName t Vt Raw F q C ∧ (V.sub C Small ∧ PackedRow V Small Zero One S e C B)))

theorem RankedRows_code (Low Small Ω Zero One Two Three Four Five Six Seven Par Var namedδ δ Raw F EncName q e S t Vt C B : Nat) :
    codesIn (fun V U r => RankedRows V U
      (r Low) (r Small) (r Ω) (r Zero) (r One) (r Two) (r Three) (r Four) (r Five) (r Six) (r Seven) (r
      Par) (r Var) (r namedδ) (r δ) (r Raw) (r F) (r EncName) (r q) (r e) (r S) (r t) (r Vt) (r C) (r B))
      := by
  exact changeCode
     (ciAnd (PackedFrame_code Low Small Ω Zero One Two Three Four Five Six Seven Par Var namedδ δ Raw
     EncName t Vt S) (ciAnd (Packets_code Ω Low EncName t Vt Raw F q C) (ciAnd (ciSub C Small) (row_code
     Small Zero One S e C B))))
    (fun _ _ _ => Iff.rfl)

def SameRows (V : ZFCModel.{0})
    (U Low Small Ω Zero One Two Three Four Five Six Seven Par Var namedδ δ Raw F EncName q e S K VK i Vi C0 old C B : V.obj) : Prop :=
  (RankedRows V U Low Small Ω Zero One Two Three Four Five Six Seven Par Var namedδ δ Raw F EncName q e S
  K VK C0 old ∧ RankedRows V U Low Small Ω Zero One Two Three Four Five Six Seven Par Var namedδ δ Raw F
  EncName q e S i Vi C B)

theorem SameRows_code (Low Small Ω Zero One Two Three Four Five Six Seven Par Var namedδ δ Raw F EncName q e S K VK i Vi C0 old C B : Nat) :
    codesIn (fun V U r => SameRows V U
      (r Low) (r Small) (r Ω) (r Zero) (r One) (r Two) (r Three) (r Four) (r Five) (r Six) (r Seven) (r
      Par) (r Var) (r namedδ) (r δ) (r Raw) (r F) (r EncName) (r q) (r e) (r S) (r K) (r VK) (r i) (r Vi)
      (r C0) (r old) (r C) (r B)) := by
  exact changeCode
     (ciAnd (RankedRows_code Low Small Ω Zero One Two Three Four Five Six Seven Par Var namedδ δ Raw F
     EncName q e S K VK C0 old) (RankedRows_code Low Small Ω Zero One Two Three Four Five Six Seven Par
     Var namedδ δ Raw F EncName q e S i Vi C B))
    (fun _ _ _ => Iff.rfl)

def Projected (V : ZFCModel.{0})
    (U Ω Zero One Two K α E Small old C B : V.obj) : Prop :=
  (∃ A, V.mem A U ∧ (∃ P, V.mem P U ∧ (∃ T, V.mem T U ∧ (∃ c, V.mem c U ∧ (ExactShort V U Ω Zero One Two K
  α E Small A P T c ∧ (ShortEmbedding V U Ω K A T P c ∧ (V.mem old A ∧ ScopedShortProjection V U K P c old
  C B)))))))

theorem Projected_code (Ω Zero One Two K α E Small old C B : Nat) :
    codesIn (fun V U r => Projected V U
      (r Ω) (r Zero) (r One) (r Two) (r K) (r α) (r E) (r Small) (r old) (r C) (r B)) := by
  exact changeCode
     (ciSome (ciSome (ciSome (ciSome (ciAnd (ExactShort_code (Ω+4) (Zero+4) (One+4) (Two+4) (K+4) (α+4)
     (E+4) (Small+4) 3 2 1 0) (ciAnd (ShortEmbedding_code (Ω+4) (K+4) 3 1 2 0) (ciAnd (ciMem (old+4) 3)
     (ScopedShortProjection_code (K+4) 2 0 (old+4) (C+4) (B+4)))))))))
    (fun _ _ _ => Iff.rfl)

/-- Both ranked rows use the one lower stack and satisfaction table. The constant representing the old type is read in the quotient induced by E at the requested i. -/
def CanonicalAt (V : ZFCModel.{0})
    (U Low Ω Par Var largest i q e K α E PowerP Child Masks EncName namedδ δ Small Zero One : V.obj) : Prop :=
  (∃ Two, V.mem Two Ω ∧ (∃ Three, V.mem Three Ω ∧ (∃ Four, V.mem Four Ω ∧ (∃ Five, V.mem Five Ω ∧ (∃ Six,
  V.mem Six Ω ∧ (∃ Seven, V.mem Seven Ω ∧ (Numerals V U Zero One Two Three Four Five Six Seven ∧ (BaseRank
  V U Low largest ∧ (V.mem K α ∧ (V.mem i α ∧ (V.mem α δ ∧ (ScopedRank V U α Small ∧ (Valid V U Low Small
  Ω Zero One e ∧ (∃ VK, V.mem VK U ∧ (∃ Vi, V.mem Vi U ∧ (∃ Raw, V.mem Raw U ∧ (∃ F, V.mem F U ∧ (∃ S,
  V.mem S U ∧ (∃ C0, V.mem C0 U ∧ (∃ old, V.mem old U ∧ (∃ C, V.mem C U ∧ (∃ B, V.mem B U ∧ (ScopedRank V
  U K VK ∧ (ScopedRank V U i Vi ∧ (Parse V U Ω PowerP Child Masks Raw ∧ (FreeGrammar V U Ω Five Six Seven
  Raw Var F ∧ (SameRows V U Low Small Ω Zero One Two Three Four Five Six Seven Par Var namedδ δ Raw F
  EncName q e S K VK i Vi C0 old C B ∧ Projected V U Ω Zero One Two K α E Small old C
  B)))))))))))))))))))))))))))

theorem CanonicalAt_code (Low Ω Par Var largest i q e K α E PowerP Child Masks EncName namedδ δ Small Zero One : Nat) :
    codesIn (fun V U r => CanonicalAt V U
      (r Low) (r Ω) (r Par) (r Var) (r largest) (r i) (r q) (r e) (r K) (r α) (r E) (r PowerP) (r Child)
      (r Masks) (r EncName) (r namedδ) (r δ) (r Small) (r Zero) (r One)) := by
  exact changeCode
     (ciBex Ω (ciBex (Ω+1) (ciBex (Ω+2) (ciBex (Ω+3) (ciBex (Ω+4) (ciBex (Ω+5) (ciAnd (Numerals_code
     (Zero+6) (One+6) 5 4 3 2 1 0) (ciAnd (BaseRank_code (Low+6) (largest+6)) (ciAnd (ciMem (K+6) (α+6))
     (ciAnd (ciMem (i+6) (α+6)) (ciAnd (ciMem (α+6) (δ+6)) (ciAnd (ScopedRank_code (α+6) (Small+6)) (ciAnd
     (Valid_code (Low+6) (Small+6) (Ω+6) (Zero+6) (One+6) (e+6)) (ciSome (ciSome (ciSome (ciSome (ciSome
     (ciSome (ciSome (ciSome (ciSome (ciAnd (ScopedRank_code (K+15) 8) (ciAnd (ScopedRank_code (i+15) 7)
     (ciAnd (Parse_code (Ω+15) (PowerP+15) (Child+15) (Masks+15) 6) (ciAnd (FreeGrammar_code (Ω+15) 11 10
     9 6 (Var+15) 5) (ciAnd (SameRows_code (Low+15) (Small+15) (Ω+15) (Zero+15) (One+15) 14 13 12 11 10 9
     (Par+15) (Var+15) (namedδ+15) (δ+15) 6 5 (EncName+15) (q+15) (e+15) 4 (K+15) 8 (i+15) 7 3 2 1 0)
     (Projected_code (Ω+15) (Zero+15) (One+15) 14 (K+15) (α+15) (E+15) (Small+15) 2 1
     0))))))))))))))))))))))))))))
    (fun _ _ _ => Iff.rfl)

def GraphPrefix (V : ZFCModel.{0})
    (U Low Ω Zero q a : V.obj) : Prop :=
  (V.Map a Ω Low ∧ ((∀ j, V.mem j Ω → ((¬ V.mem j q) → V.atPair a j Zero)) ∧ (∃ l, V.mem l Ω ∧ (∃ x, V.mem
  x Low ∧ (ScopedNext V U l q ∧ (V.atPair a l x ∧ (¬ x = Zero)))))))

theorem GraphPrefix_code (Low Ω Zero q a : Nat) :
    codesIn (fun V U r => GraphPrefix V U
      (r Low) (r Ω) (r Zero) (r q) (r a)) := by
  exact changeCode
     (ciAnd (ciMap a Ω Low) (ciAnd (ciBall Ω (ciImp (ciNot (ciMem 0 (q+1))) (ciEntry (a+1) 0 (Zero+1))))
     (ciBex Ω (ciBex (Low+1) (ciAnd (scopedNextCode 1 (q+2)) (ciAnd (ciEntry (a+2) 1 0) (ciNot (ciEq 0
     (Zero+2)))))))))
    (fun _ _ _ => Iff.rfl)

def FieldEquality (V : ZFCModel.{0})
    (_U Low Ω Zero One Small a e : V.obj) : Prop :=
  (∀ j, V.mem j Ω → (∀ x, V.mem x Low → (V.atPair a j x ↔ ReadValue V Low Small Zero One e j x)))

theorem FieldEquality_code (Low Ω Zero One Small a e : Nat) :
    codesIn (fun V U r => FieldEquality V U
      (r Low) (r Ω) (r Zero) (r One) (r Small) (r a) (r e)) := by
  exact changeCode
     (ciBall Ω (ciBall (Low+1) (ciIff (ciEntry (a+2) 1 0) (value_code (Low+2) (Small+2) (Zero+2) (One+2)
     (e+2) 1 0))))
    (fun _ _ _ => Iff.rfl)

def SamePackedStack (V : ZFCModel.{0})
    (_U Low Ω Zero One VK t Small e : V.obj) : Prop :=
  (∀ j, V.mem j Ω → (∀ x, V.mem x Low → (ReadValue V Low VK Zero One t j x ↔ ReadValue V Low Small Zero
  One e j x)))

theorem SamePackedStack_code (Low Ω Zero One VK t Small e : Nat) :
    codesIn (fun V U r => SamePackedStack V U
      (r Low) (r Ω) (r Zero) (r One) (r VK) (r t) (r Small) (r e)) := by
  exact changeCode
     (ciBall Ω (ciBall (Low+1) (ciIff (value_code (Low+2) (VK+2) (Zero+2) (One+2) (t+2) 1 0) (value_code
     (Low+2) (Small+2) (Zero+2) (One+2) (e+2) 1 0))))
    (fun _ _ _ => Iff.rfl)

/-- Graph input for the original preflight binder. The final retained value must be nonempty so its support determines q uniquely. -/
def GraphStrength (V : ZFCModel.{0})
    (U Low Ω Par Var largest i a K α E PowerP Child Masks EncName namedδ δ : V.obj) : Prop :=
  (∃ Zero, V.mem Zero Ω ∧ (∃ One, V.mem One Ω ∧ (∃ q, V.mem q Ω ∧ (∃ Small, V.mem Small U ∧ (∃ e, V.mem e
  Low ∧ (GraphPrefix V U Low Ω Zero q a ∧ (FieldEquality V U Low Ω Zero One Small a e ∧ CanonicalAt V U
  Low Ω Par Var largest i q e K α E PowerP Child Masks EncName namedδ δ Small Zero One)))))))

theorem GraphStrength_code (Low Ω Par Var largest i a K α E PowerP Child Masks EncName namedδ δ : Nat) :
    codesIn (fun V U r => GraphStrength V U
      (r Low) (r Ω) (r Par) (r Var) (r largest) (r i) (r a) (r K) (r α) (r E) (r PowerP) (r Child) (r
      Masks) (r EncName) (r namedδ) (r δ)) := by
  exact changeCode
     (ciBex Ω (ciBex (Ω+1) (ciBex (Ω+2) (ciSome (ciBex (Low+4) (ciAnd (GraphPrefix_code (Low+5) (Ω+5) 4 2
     (a+5)) (ciAnd (FieldEquality_code (Low+5) (Ω+5) 4 3 1 (a+5) 0) (CanonicalAt_code (Low+5) (Ω+5)
     (Par+5) (Var+5) (largest+5) (i+5) 2 0 (K+5) (α+5) (E+5) (PowerP+5) (Child+5) (Masks+5) (EncName+5)
     (namedδ+5) (δ+5) 1 4 3))))))))
    (fun _ _ _ => Iff.rfl)

/-- The compressed input explicitly records q and the stack tagged in the fixed V_K. Its decoding at each α is required to agree in all slots. -/
def TaggedStrength (V : ZFCModel.{0})
    (U Low Ω Par Var largest i a K α E PowerP Child Masks EncName namedδ δ : V.obj) : Prop :=
  (∃ Zero, V.mem Zero Ω ∧ (∃ One, V.mem One Ω ∧ (∃ q, V.mem q Ω ∧ (∃ VK, V.mem VK U ∧ (∃ t, V.mem t Low ∧
  (∃ Small, V.mem Small U ∧ (∃ e, V.mem e Low ∧ (ScopedRank V U K VK ∧ (ScopedTaggedSlot V VK Zero One q t
  a ∧ (Valid V U Low VK Ω Zero One t ∧ (SamePackedStack V U Low Ω Zero One VK t Small e ∧ CanonicalAt V U
  Low Ω Par Var largest i q e K α E PowerP Child Masks EncName namedδ δ Small Zero One)))))))))))

theorem TaggedStrength_code (Low Ω Par Var largest i a K α E PowerP Child Masks EncName namedδ δ : Nat) :
    codesIn (fun V U r => TaggedStrength V U
      (r Low) (r Ω) (r Par) (r Var) (r largest) (r i) (r a) (r K) (r α) (r E) (r PowerP) (r Child) (r
      Masks) (r EncName) (r namedδ) (r δ)) := by
  exact changeCode
     (ciBex Ω (ciBex (Ω+1) (ciBex (Ω+2) (ciSome (ciBex (Low+4) (ciSome (ciBex (Low+6) (ciAnd
     (ScopedRank_code (K+7) 3) (ciAnd (tagged_slot_formula 3 6 5 4 2 (a+7)) (ciAnd (Valid_code (Low+7) 3
     (Ω+7) 6 5 2) (ciAnd (SamePackedStack_code (Low+7) (Ω+7) 6 5 3 2 1 0) (CanonicalAt_code (Low+7) (Ω+7)
     (Par+7) (Var+7) (largest+7) (i+7) 4 0 (K+7) (α+7) (E+7) (PowerP+7) (Child+7) (Masks+7) (EncName+7)
     (namedδ+7) (δ+7) 1 6 5))))))))))))
    (fun _ _ _ => Iff.rfl)

def TaggedStretch (V : ZFCModel.{0})
    (U Low Ω Par Var largest a K PowerP Child Masks EncName namedδ δ : V.obj) : Prop :=
  (∀ i, V.mem i U → (V.mem i δ → (∃ α, V.mem α U ∧ (∃ E, V.mem E U ∧ (V.mem i α ∧ (V.mem α δ ∧
  (ScopedDeltaInside V U δ E ∧ (RankInaccessibleAt V U α ∧ TaggedStrength V U Low Ω Par Var largest i a K
  α E PowerP Child Masks EncName namedδ δ))))))))

theorem TaggedStretch_code (Low Ω Par Var largest a K PowerP Child Masks EncName namedδ δ : Nat) :
    codesIn (fun V U r => TaggedStretch V U
      (r Low) (r Ω) (r Par) (r Var) (r largest) (r a) (r K) (r PowerP) (r Child) (r Masks) (r EncName) (r
      namedδ) (r δ)) := by
  exact changeCode
     (ciAll (ciImp (ciMem 0 (δ+1)) (ciSome (ciSome (ciAnd (ciMem 2 1) (ciAnd (ciMem 1 (δ+3)) (ciAnd
     (native_scoped_delta_inside_code (δ+3) 0) (ciAnd (native_rank_inaccessible_code 1)
     (TaggedStrength_code (Low+3) (Ω+3) (Par+3) (Var+3) (largest+3) 2 (a+3) (K+3) 1 0 (PowerP+3) (Child+3)
     (Masks+3) (EncName+3) (namedδ+3) (δ+3))))))))))
    (fun _ _ _ => Iff.rfl)

end IU13B1.RankClock.Rule5.Scope

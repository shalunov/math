import IU13BNativeRule5ScopedRankCode

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 8000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

def Edge (V : ZFCModel.{0})
    (U e tag i j : V.obj) : Prop :=
  (∃ r, V.mem r U ∧ (V.atPair e tag r ∧ V.atPair r i j))

theorem Edge_code (e tag i j : Nat) :
    codesIn (fun V U r => Edge V U
      (r e) (r tag) (r i) (r j)) := by
  exact changeCode
     (ciSome (ciAnd (ciEntry (e+1) (tag+1) 0) (ciEntry 0 (i+1) (j+1))))
    (fun _ _ _ => Iff.rfl)

def Grammar (V : ZFCModel.{0})
    (U Ω Child Masks e k : V.obj) : Prop :=
  ((∀ t, V.mem t Ω → (∀ i, V.mem i Ω → (∀ j, V.mem j Ω → (∀ l, V.mem l Ω → (Edge V U e t i j → (Edge V U e
  t i l → j = l)))))) ∧ ((∀ i, V.mem i Ω → (∃ m, V.mem m Masks ∧ (∀ t, V.mem t Ω → ((∃ j, V.mem j Ω ∧ Edge
  V U e t i j) ↔ V.mem t m)))) ∧ (∀ t, V.mem t Child → (∀ i, V.mem i Ω → (∀ j, V.mem j Ω → (∀ n, V.mem n Ω
  → (∀ m, V.mem m Ω → (Edge V U e t i j → (V.atPair k i n → (V.atPair k j m → V.mem m n))))))))))

theorem Grammar_code (Ω Child Masks e k : Nat) :
    codesIn (fun V U r => Grammar V U
      (r Ω) (r Child) (r Masks) (r e) (r k)) := by
  exact changeCode
     (ciAnd (ciBall Ω (ciBall (Ω+1) (ciBall (Ω+2) (ciBall (Ω+3) (ciImp (Edge_code (e+4) 3 2 1) (ciImp
     (Edge_code (e+4) 3 2 0) (ciEq 1 0))))))) (ciAnd (ciBall Ω (ciBex (Masks+1) (ciBall (Ω+2) (ciIff
     (ciBex (Ω+3) (Edge_code (e+4) 1 3 0)) (ciMem 0 1))))) (ciBall Child (ciBall (Ω+1) (ciBall (Ω+2)
     (ciBall (Ω+3) (ciBall (Ω+4) (ciImp (Edge_code (e+5) 4 3 2) (ciImp (ciEntry (k+5) 3 1) (ciImp (ciEntry
     (k+5) 2 0) (ciMem 0 1)))))))))))
    (fun _ _ _ => Iff.rfl)

def Parse (V : ZFCModel.{0})
    (U Ω PowerP Child Masks Raw : V.obj) : Prop :=
  (∀ c, V.mem c U → (V.mem c Raw ↔ (∃ e, V.mem e U ∧ (∃ k, V.mem k U ∧ (∃ i, V.mem i Ω ∧ (∃ r, V.mem r U ∧
  (V.Map e Ω PowerP ∧ (V.Map k Ω Ω ∧ (r = V.ordered e k ∧ (c = V.ordered r i ∧ Grammar V U Ω Child Masks e
  k))))))))))

theorem Parse_code (Ω PowerP Child Masks Raw : Nat) :
    codesIn (fun V U r => Parse V U
      (r Ω) (r PowerP) (r Child) (r Masks) (r Raw)) := by
  exact changeCode
     (ciAll (ciIff (ciMem 0 (Raw+1)) (ciSome (ciSome (ciBex (Ω+3) (ciSome (ciAnd (ciMap 3 (Ω+5)
     (PowerP+5)) (ciAnd (ciMap 2 (Ω+5) (Ω+5)) (ciAnd (ciOrdered 0 3 2) (ciAnd (ciOrdered 4 0 1)
     (Grammar_code (Ω+5) (Child+5) (Masks+5) 3 2)))))))))))
    (fun _ _ _ => Iff.rfl)

def OperandAt (V : ZFCModel.{0})
    (U c t j : V.obj) : Prop :=
  (∃ r, V.mem r U ∧ (∃ i, V.mem i U ∧ (∃ e, V.mem e U ∧ (∃ k, V.mem k U ∧ (c = V.ordered r i ∧ (r =
  V.ordered e k ∧ Edge V U e t i j))))))

theorem OperandAt_code (c t j : Nat) :
    codesIn (fun V U r => OperandAt V U
      (r c) (r t) (r j)) := by
  exact changeCode
     (ciSome (ciSome (ciSome (ciSome (ciAnd (ciOrdered (c+4) 3 2) (ciAnd (ciOrdered 3 1 0) (Edge_code 1
     (t+4) 2 (j+4))))))))
    (fun _ _ _ => Iff.rfl)

def ChildAt (V : ZFCModel.{0})
    (U c t d : V.obj) : Prop :=
  (∃ r, V.mem r U ∧ (∃ i, V.mem i U ∧ (∃ j, V.mem j U ∧ (∃ e, V.mem e U ∧ (∃ k, V.mem k U ∧ (c = V.ordered
  r i ∧ (r = V.ordered e k ∧ (d = V.ordered r j ∧ Edge V U e t i j))))))))

theorem ChildAt_code (c t d : Nat) :
    codesIn (fun V U r => ChildAt V U
      (r c) (r t) (r d)) := by
  exact changeCode
     (ciSome (ciSome (ciSome (ciSome (ciSome (ciAnd (ciOrdered (c+5) 4 3) (ciAnd (ciOrdered 4 1 0) (ciAnd
     (ciOrdered (d+5) 4 2) (Edge_code 1 (t+5) 3 2)))))))))
    (fun _ _ _ => Iff.rfl)

def FreeGrammar (V : ZFCModel.{0})
    (U Ω Five Six Seven Raw Var F : V.obj) : Prop :=
  (∀ c, V.mem c Raw → (∀ j, V.mem j Ω → (V.atPair F c j ↔ ((∃ t, V.mem t Five ∧ (∃ a, V.mem a Ω ∧
  (OperandAt V U c t a ∧ V.atPair Var a j))) ∨ ((∃ d, V.mem d Raw ∧ ((ChildAt V U c Five d ∨ ChildAt V U c
  Six d) ∧ V.atPair F d j)) ∨ (∃ d, V.mem d Raw ∧ (∃ n, V.mem n Ω ∧ (ChildAt V U c Seven d ∧ (ScopedNext V
  U j n ∧ V.atPair F d n)))))))))

theorem FreeGrammar_code (Ω Five Six Seven Raw Var F : Nat) :
    codesIn (fun V U r => FreeGrammar V U
      (r Ω) (r Five) (r Six) (r Seven) (r Raw) (r Var) (r F)) := by
  exact changeCode
     (ciBall Raw (ciBall (Ω+1) (ciIff (ciEntry (F+2) 1 0) (ciOr (ciBex (Five+2) (ciBex (Ω+3) (ciAnd
     (OperandAt_code 3 1 0) (ciEntry (Var+4) 0 2)))) (ciOr (ciBex (Raw+2) (ciAnd (ciOr (ChildAt_code 2
     (Five+3) 0) (ChildAt_code 2 (Six+3) 0)) (ciEntry (F+3) 0 1))) (ciBex (Raw+2) (ciBex (Ω+3) (ciAnd
     (ChildAt_code 3 (Seven+4) 1) (ciAnd (scopedNextCode 2 0) (ciEntry (F+4) 1 0))))))))))
    (fun _ _ _ => Iff.rfl)

/-- Finite partial dictionaries over the encoded name slots. The distinguished δ slot is resolved separately. -/
def CanonicalName (V : ZFCModel.{0})
    (U Ω Low EncName t Vt m : V.obj) : Prop :=
  (∃ n, V.mem n Ω ∧ (∃ D, V.mem D U ∧ (V.Map m D Low ∧ (∀ j, V.mem j D → ((∃ l, V.mem l n ∧ V.atPair
  EncName l j) ∧ (∀ x, V.mem x Low → (V.atPair m j x → (V.mem x Vt ∨ x = t))))))))

theorem CanonicalName_code (Ω Low EncName t Vt m : Nat) :
    codesIn (fun V U r => CanonicalName V U
      (r Ω) (r Low) (r EncName) (r t) (r Vt) (r m)) := by
  exact changeCode
     (ciBex Ω (ciSome (ciAnd (ciMap (m+2) 0 (Low+2)) (ciBall 0 (ciAnd (ciBex 2 (ciEntry (EncName+4) 0 1))
     (ciBall (Low+3) (ciImp (ciEntry (m+4) 1 0) (ciOr (ciMem 0 (Vt+4)) (ciEq 0 (t+4))))))))))
    (fun _ _ _ => Iff.rfl)

def Packets (V : ZFCModel.{0})
    (U Ω Low EncName t Vt Raw F q C : V.obj) : Prop :=
  (∀ p, V.mem p U → (V.mem p C ↔ (∃ c, V.mem c Raw ∧ (∃ m, V.mem m U ∧ (p = V.ordered c m ∧ (CanonicalName
  V U Ω Low EncName t Vt m ∧ (∀ j, V.mem j Ω → (V.atPair F c j → V.mem j q))))))))

theorem Packets_code (Ω Low EncName t Vt Raw F q C : Nat) :
    codesIn (fun V U r => Packets V U
      (r Ω) (r Low) (r EncName) (r t) (r Vt) (r Raw) (r F) (r q) (r C)) := by
  exact changeCode
     (ciAll (ciIff (ciMem 0 (C+1)) (ciBex (Raw+1) (ciSome (ciAnd (ciOrdered 2 1 0) (ciAnd
     (CanonicalName_code (Ω+3) (Low+3) (EncName+3) (t+3) (Vt+3) 0) (ciBall (Ω+3) (ciImp (ciEntry (F+4) 2
     0) (ciMem 0 (q+4))))))))))
    (fun _ _ _ => Iff.rfl)

end IU13B1.RankClock.Rule5.Scope

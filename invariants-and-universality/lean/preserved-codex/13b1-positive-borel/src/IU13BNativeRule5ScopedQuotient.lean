import IU13BNativeRule5ScopedRankCode

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 8000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

def Support (V : ZFCModel.{0})
    (U n K D : V.obj) : Prop :=
  (∀ z, V.mem z U → (V.mem z D ↔ V.Map z n K))

theorem Support_code (n K D : Nat) :
    codesIn (fun V U r => Support V U
      (r n) (r K) (r D)) := by
  exact changeCode
     (ciAll (ciIff (ciMem 0 (D+1)) (ciMap 0 (n+1) (K+1))))
    (fun _ _ _ => Iff.rfl)

def ConstantValue (V : ZFCModel.{0})
    (U K P c x y : V.obj) : Prop :=
  (∃ f, V.mem f U ∧ (∃ a, V.mem a U ∧ (∃ p, V.mem p P ∧ (p = V.ordered f a ∧ ((∀ b, V.mem b K → V.atPair f
  b x) ∧ V.atPair c p y)))))

theorem ConstantValue_code (K P c x y : Nat) :
    codesIn (fun V U r => ConstantValue V U
      (r K) (r P) (r c) (r x) (r y)) := by
  exact changeCode
     (ciSome (ciSome (ciBex (P+2) (ciAnd (ciOrdered 0 2 1) (ciAnd (ciBall (K+3) (ciEntry 3 0 (x+4)))
     (ciEntry (c+3) 0 (y+3)))))))
    (fun _ _ _ => Iff.rfl)

def TowerValue (V : ZFCModel.{0})
    (U E n B Y : V.obj) : Prop :=
  (∃ z, V.mem z U ∧ (z = V.ordered n B ∧ V.atPair E z Y))

theorem TowerValue_code (E n B Y : Nat) :
    codesIn (fun V U r => TowerValue V U
      (r E) (r n) (r B) (r Y)) := by
  exact changeCode
     (ciSome (ciAnd (ciOrdered 0 (n+1) (B+1)) (ciEntry (E+1) 0 (Y+1))))
    (fun _ _ _ => Iff.rfl)

/-- Every arity of E uses the same map on constants as the short quotient. -/
def TowerRows (V : ZFCModel.{0})
    (U Ω K α E I P c : V.obj) : Prop :=
  (∀ n, V.mem n Ω → (∃ D, V.mem D U ∧ (∃ L, V.mem L U ∧ (Support V U n K D ∧ (Support V U n α L ∧ (∀ B,
  V.mem B U → (V.sub B D → (∃ d, V.mem d U ∧ (∃ Y, V.mem Y U ∧ (∃ v, V.mem v U ∧ (d = V.ordered n B ∧
  (V.mem d I ∧ (V.atPair E d Y ∧ (V.sub Y L ∧ (ConstantValue V U K P c B v ∧ (∀ z, V.mem z L → (V.mem z Y
  ↔ V.mem z v)))))))))))))))))

theorem TowerRows_code (Ω K α E I P c : Nat) :
    codesIn (fun V U r => TowerRows V U
      (r Ω) (r K) (r α) (r E) (r I) (r P) (r c)) := by
  exact changeCode
     (ciBall Ω (ciSome (ciSome (ciAnd (Support_code 2 (K+3) 1) (ciAnd (Support_code 2 (α+3) 0) (ciAll
     (ciImp (ciSub 0 2) (ciSome (ciSome (ciSome (ciAnd (ciOrdered 2 6 3) (ciAnd (ciMem 2 (I+7)) (ciAnd
     (ciEntry (E+7) 2 1) (ciAnd (ciSub 1 4) (ciAnd (ConstantValue_code (K+7) (P+7) (c+7) 3 0) (ciBall 4
     (ciIff (ciMem 0 2) (ciMem 0 1))))))))))))))))))
    (fun _ _ _ => Iff.rfl)

def TowerKeys (V : ZFCModel.{0})
    (U Ω K I : V.obj) : Prop :=
  (∀ p, V.mem p U → (V.mem p I ↔ (∃ n, V.mem n Ω ∧ (∃ D, V.mem D U ∧ (∃ B, V.mem B U ∧ (Support V U n K D
  ∧ (V.sub B D ∧ p = V.ordered n B)))))))

theorem TowerKeys_code (Ω K I : Nat) :
    codesIn (fun V U r => TowerKeys V U
      (r Ω) (r K) (r I)) := by
  exact changeCode
     (ciAll (ciIff (ciMem 0 (I+1)) (ciBex (Ω+1) (ciSome (ciSome (ciAnd (Support_code 2 (K+4) 1) (ciAnd
     (ciSub 0 1) (ciOrdered 3 2 0))))))))
    (fun _ _ _ => Iff.rfl)

/-- A unary support in D is exactly a one-slot function into D. -/
def SeedMember (V : ZFCModel.{0})
    (U Zero One E D a : V.obj) : Prop :=
  (∃ N, V.mem N U ∧ (∃ Y, V.mem Y U ∧ (∃ z, V.mem z U ∧ (Support V U One D N ∧ (TowerValue V U E One N Y ∧
  (V.mem z Y ∧ V.atPair z Zero a))))))

theorem SeedMember_code (Zero One E D a : Nat) :
    codesIn (fun V U r => SeedMember V U
      (r Zero) (r One) (r E) (r D) (r a)) := by
  exact changeCode
     (ciSome (ciSome (ciSome (ciAnd (Support_code (One+3) (D+3) 2) (ciAnd (TowerValue_code (E+3) (One+3) 2
     1) (ciAnd (ciMem 0 1) (ciEntry 0 (Zero+3) (a+3))))))))
    (fun _ _ _ => Iff.rfl)

def Representative (V : ZFCModel.{0})
    (U Zero One K A α E p : V.obj) : Prop :=
  (∃ f, V.mem f U ∧ (∃ a, V.mem a α ∧ (∃ D, V.mem D U ∧ (V.sub D K ∧ (V.Map f D A ∧ (SeedMember V U Zero
  One E D a ∧ p = V.ordered f a))))))

theorem Representative_code (Zero One K A α E p : Nat) :
    codesIn (fun V U r => Representative V U
      (r Zero) (r One) (r K) (r A) (r α) (r E) (r p)) := by
  exact changeCode
     (ciSome (ciBex (α+1) (ciSome (ciAnd (ciSub 0 (K+3)) (ciAnd (ciMap 2 0 (A+3)) (ciAnd (SeedMember_code
     (Zero+3) (One+3) (E+3) 0 1) (ciOrdered (p+3) 2 1)))))))
    (fun _ _ _ => Iff.rfl)

def SeedBinary (V : ZFCModel.{0})
    (U Zero One Two K f g B : V.obj) : Prop :=
  (∀ z, V.mem z U → (V.mem z B ↔ (V.Map z Two K ∧ (∃ i, V.mem i K ∧ (∃ j, V.mem j K ∧ (∃ u, V.mem u U ∧ (∃
  v, V.mem v U ∧ (V.atPair z Zero i ∧ (V.atPair z One j ∧ (V.atPair f i u ∧ (V.atPair g j v ∧ u =
  v)))))))))))

theorem SeedBinary_code (Zero One Two K f g B : Nat) :
    codesIn (fun V U r => SeedBinary V U
      (r Zero) (r One) (r Two) (r K) (r f) (r g) (r B)) := by
  exact changeCode
     (ciAll (ciIff (ciMem 0 (B+1)) (ciAnd (ciMap 0 (Two+1) (K+1)) (ciBex (K+1) (ciBex (K+2) (ciSome
     (ciSome (ciAnd (ciEntry 4 (Zero+5) 3) (ciAnd (ciEntry 4 (One+5) 2) (ciAnd (ciEntry (f+5) 3 1) (ciAnd
     (ciEntry (g+5) 2 0) (ciEq 1 0))))))))))))
    (fun _ _ _ => Iff.rfl)

def SeedBinaryMem (V : ZFCModel.{0})
    (U Zero One Two K f g B : V.obj) : Prop :=
  (∀ z, V.mem z U → (V.mem z B ↔ (V.Map z Two K ∧ (∃ i, V.mem i K ∧ (∃ j, V.mem j K ∧ (∃ u, V.mem u U ∧ (∃
  v, V.mem v U ∧ (V.atPair z Zero i ∧ (V.atPair z One j ∧ (V.atPair f i u ∧ (V.atPair g j v ∧ V.mem u
  v)))))))))))

theorem SeedBinaryMem_code (Zero One Two K f g B : Nat) :
    codesIn (fun V U r => SeedBinaryMem V U
      (r Zero) (r One) (r Two) (r K) (r f) (r g) (r B)) := by
  exact changeCode
     (ciAll (ciIff (ciMem 0 (B+1)) (ciAnd (ciMap 0 (Two+1) (K+1)) (ciBex (K+1) (ciBex (K+2) (ciSome
     (ciSome (ciAnd (ciEntry 4 (Zero+5) 3) (ciAnd (ciEntry 4 (One+5) 2) (ciAnd (ciEntry (f+5) 3 1) (ciAnd
     (ciEntry (g+5) 2 0) (ciMem 1 0))))))))))))
    (fun _ _ _ => Iff.rfl)

def Test (V : ZFCModel.{0})
    (U Zero One Two K E p q : V.obj) : Prop :=
  (∃ f, V.mem f U ∧ (∃ g, V.mem g U ∧ (∃ a, V.mem a U ∧ (∃ b, V.mem b U ∧ (∃ B, V.mem B U ∧ (∃ Y, V.mem Y
  U ∧ (∃ z, V.mem z U ∧ (p = V.ordered f a ∧ (q = V.ordered g b ∧ (SeedBinary V U Zero One Two K f g B ∧
  (TowerValue V U E Two B Y ∧ (V.mem z Y ∧ (V.atPair z Zero a ∧ V.atPair z One b)))))))))))))

theorem Test_code (Zero One Two K E p q : Nat) :
    codesIn (fun V U r => Test V U
      (r Zero) (r One) (r Two) (r K) (r E) (r p) (r q)) := by
  exact changeCode
     (ciSome (ciSome (ciSome (ciSome (ciSome (ciSome (ciSome (ciAnd (ciOrdered (p+7) 6 4) (ciAnd
     (ciOrdered (q+7) 5 3) (ciAnd (SeedBinary_code (Zero+7) (One+7) (Two+7) (K+7) 6 5 2) (ciAnd
     (TowerValue_code (E+7) (Two+7) 2 1) (ciAnd (ciMem 0 1) (ciAnd (ciEntry 0 (Zero+7) 4) (ciEntry 0
     (One+7) 3))))))))))))))
    (fun _ _ _ => Iff.rfl)

def TestMem (V : ZFCModel.{0})
    (U Zero One Two K E p q : V.obj) : Prop :=
  (∃ f, V.mem f U ∧ (∃ g, V.mem g U ∧ (∃ a, V.mem a U ∧ (∃ b, V.mem b U ∧ (∃ B, V.mem B U ∧ (∃ Y, V.mem Y
  U ∧ (∃ z, V.mem z U ∧ (p = V.ordered f a ∧ (q = V.ordered g b ∧ (SeedBinaryMem V U Zero One Two K f g B
  ∧ (TowerValue V U E Two B Y ∧ (V.mem z Y ∧ (V.atPair z Zero a ∧ V.atPair z One b)))))))))))))

theorem TestMem_code (Zero One Two K E p q : Nat) :
    codesIn (fun V U r => TestMem V U
      (r Zero) (r One) (r Two) (r K) (r E) (r p) (r q)) := by
  exact changeCode
     (ciSome (ciSome (ciSome (ciSome (ciSome (ciSome (ciSome (ciAnd (ciOrdered (p+7) 6 4) (ciAnd
     (ciOrdered (q+7) 5 3) (ciAnd (SeedBinaryMem_code (Zero+7) (One+7) (Two+7) (K+7) 6 5 2) (ciAnd
     (TowerValue_code (E+7) (Two+7) 2 1) (ciAnd (ciMem 0 1) (ciAnd (ciEntry 0 (Zero+7) 4) (ciEntry 0
     (One+7) 3))))))))))))))
    (fun _ _ _ => Iff.rfl)

def Collapse (V : ZFCModel.{0})
    (U Zero One Two K A α E P T c : V.obj) : Prop :=
  ((∀ p, V.mem p U → (V.mem p P ↔ Representative V U Zero One K A α E p)) ∧ (V.Map c P T ∧ ((∀ y, V.mem y
  T → (∃ p, V.mem p P ∧ V.atPair c p y)) ∧ ((∀ y, V.mem y T → V.sub y T) ∧ (∀ p, V.mem p P → (∀ q, V.mem q
  P → (∀ x, V.mem x T → (∀ y, V.mem y T → (V.atPair c p x → (V.atPair c q y → ((x = y ↔ Test V U Zero One
  Two K E p q) ∧ (V.mem x y ↔ TestMem V U Zero One Two K E p q))))))))))))

theorem Collapse_code (Zero One Two K A α E P T c : Nat) :
    codesIn (fun V U r => Collapse V U
      (r Zero) (r One) (r Two) (r K) (r A) (r α) (r E) (r P) (r T) (r c)) := by
  exact changeCode
     (ciAnd (ciAll (ciIff (ciMem 0 (P+1)) (Representative_code (Zero+1) (One+1) (K+1) (A+1) (α+1) (E+1)
     0))) (ciAnd (ciMap c P T) (ciAnd (ciBall T (ciBex (P+1) (ciEntry (c+2) 0 1))) (ciAnd (ciBall T (ciSub
     0 (T+1))) (ciBall P (ciBall (P+1) (ciBall (T+2) (ciBall (T+3) (ciImp (ciEntry (c+4) 3 1) (ciImp
     (ciEntry (c+4) 2 0) (ciAnd (ciIff (ciEq 1 0) (Test_code (Zero+4) (One+4) (Two+4) (K+4) (E+4) 3 2))
     (ciIff (ciMem 1 0) (TestMem_code (Zero+4) (One+4) (Two+4) (K+4) (E+4) 3 2)))))))))))))
    (fun _ _ _ => Iff.rfl)

/-- The collapse contains all of Vα and misses a member of V_(α+1). Its critical point, supports and every extender test are read on the same quotient. -/
def ExactShort (V : ZFCModel.{0})
    (U Ω Zero One Two K α E Vα A P T c : V.obj) : Prop :=
  (ScopedPower V U Vα A ∧ (V.mem K α ∧ (Collapse V U Zero One Two K A α E P T c ∧ ((∀ b, V.mem b K →
  ConstantValue V U K P c b b) ∧ ((∃ moved, V.mem moved T ∧ (ConstantValue V U K P c K moved ∧ V.mem K
  moved)) ∧ (V.sub Vα T ∧ ((∃ z, V.mem z A ∧ (¬ V.mem z T)) ∧ (∃ I, V.mem I U ∧ (∃ R, V.mem R U ∧ (V.Map E
  I R ∧ (TowerKeys V U Ω K I ∧ TowerRows V U Ω K α E I P c)))))))))))

theorem ExactShort_code (Ω Zero One Two K α E Vα A P T c : Nat) :
    codesIn (fun V U r => ExactShort V U
      (r Ω) (r Zero) (r One) (r Two) (r K) (r α) (r E) (r Vα) (r A) (r P) (r T) (r c)) := by
  exact changeCode
     (ciAnd (ScopedPower_code Vα A) (ciAnd (ciMem K α) (ciAnd (Collapse_code Zero One Two K A α E P T c)
     (ciAnd (ciBall K (ConstantValue_code (K+1) (P+1) (c+1) 0 0)) (ciAnd (ciBex T (ciAnd
     (ConstantValue_code (K+1) (P+1) (c+1) (K+1) 0) (ciMem (K+1) 0))) (ciAnd (ciSub Vα T) (ciAnd (ciBex A
     (ciNot (ciMem 0 (T+1)))) (ciSome (ciSome (ciAnd (ciMap (E+2) 1 0) (ciAnd (TowerKeys_code (Ω+2) (K+2)
     1) (TowerRows_code (Ω+2) (K+2) (α+2) (E+2) 1 (P+2) (c+2)))))))))))))
    (fun _ _ _ => Iff.rfl)

end IU13B1.RankClock.Rule5.Scope

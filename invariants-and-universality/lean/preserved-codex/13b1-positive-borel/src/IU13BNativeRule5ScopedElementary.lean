import IU13BNativeRule5ScopedQuotient

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 8000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

def Pointwise (V : ZFCModel.{0})
    (_U n X Y j s t : V.obj) : Prop :=
  (∀ i, V.mem i n → (∃ x, V.mem x X ∧ (∃ y, V.mem y Y ∧ (V.atPair s i x ∧ (V.atPair t i y ∧ V.atPair j x
  y)))))

theorem Pointwise_code (n X Y j s t : Nat) :
    codesIn (fun V U r => Pointwise V U
      (r n) (r X) (r Y) (r j) (r s) (r t)) := by
  exact changeCode
     (ciBall n (ciBex (X+1) (ciBex (Y+2) (ciAnd (ciEntry (s+3) 2 1) (ciAnd (ciEntry (t+3) 2 0) (ciEntry
     (j+3) 1 0))))))
    (fun _ _ _ => Iff.rfl)

def Injective (V : ZFCModel.{0})
    (_U X Y j : V.obj) : Prop :=
  (∀ x, V.mem x X → (∀ y, V.mem y X → (∀ z, V.mem z Y → (V.atPair j x z → (V.atPair j y z → x = y)))))

theorem Injective_code (X Y j : Nat) :
    codesIn (fun V U r => Injective V U
      (r X) (r Y) (r j)) := by
  exact changeCode
     (ciBall X (ciBall (X+1) (ciBall (Y+2) (ciImp (ciEntry (j+3) 2 0) (ciImp (ciEntry (j+3) 1 0) (ciEq 2
     1))))))
    (fun _ _ _ => Iff.rfl)

def Equality (V : ZFCModel.{0})
    (U S D i j : V.obj) : Prop :=
  (∀ s, V.mem s U → (V.mem s D ↔ (V.mem s S ∧ (∃ x, V.mem x U ∧ (∃ y, V.mem y U ∧ (V.atPair s i x ∧
  (V.atPair s j y ∧ x = y)))))))

theorem Equality_code (S D i j : Nat) :
    codesIn (fun V U r => Equality V U
      (r S) (r D) (r i) (r j)) := by
  exact changeCode
     (ciAll (ciIff (ciMem 0 (D+1)) (ciAnd (ciMem 0 (S+1)) (ciSome (ciSome (ciAnd (ciEntry 2 (i+3) 1)
     (ciAnd (ciEntry 2 (j+3) 0) (ciEq 1 0))))))))
    (fun _ _ _ => Iff.rfl)

def Membership (V : ZFCModel.{0})
    (U S D i j : V.obj) : Prop :=
  (∀ s, V.mem s U → (V.mem s D ↔ (V.mem s S ∧ (∃ x, V.mem x U ∧ (∃ y, V.mem y U ∧ (V.atPair s i x ∧
  (V.atPair s j y ∧ V.mem x y)))))))

theorem Membership_code (S D i j : Nat) :
    codesIn (fun V U r => Membership V U
      (r S) (r D) (r i) (r j)) := by
  exact changeCode
     (ciAll (ciIff (ciMem 0 (D+1)) (ciAnd (ciMem 0 (S+1)) (ciSome (ciSome (ciAnd (ciEntry 2 (i+3) 1)
     (ciAnd (ciEntry 2 (j+3) 0) (ciMem 1 0))))))))
    (fun _ _ _ => Iff.rfl)

def Minus (V : ZFCModel.{0})
    (U S D L : V.obj) : Prop :=
  (∀ s, V.mem s U → (V.mem s L ↔ (V.mem s S ∧ (¬ V.mem s D))))

theorem Minus_code (S D L : Nat) :
    codesIn (fun V U r => Minus V U
      (r S) (r D) (r L)) := by
  exact changeCode
     (ciAll (ciIff (ciMem 0 (L+1)) (ciAnd (ciMem 0 (S+1)) (ciNot (ciMem 0 (D+1))))))
    (fun _ _ _ => Iff.rfl)

def Meet (V : ZFCModel.{0})
    (U D P L : V.obj) : Prop :=
  (∀ s, V.mem s U → (V.mem s L ↔ (V.mem s D ∧ V.mem s P)))

theorem Meet_code (D P L : Nat) :
    codesIn (fun V U r => Meet V U
      (r D) (r P) (r L)) := by
  exact changeCode
     (ciAll (ciIff (ciMem 0 (L+1)) (ciAnd (ciMem 0 (D+1)) (ciMem 0 (P+1)))))
    (fun _ _ _ => Iff.rfl)

def Project (V : ZFCModel.{0})
    (U n S D i L : V.obj) : Prop :=
  (∀ s, V.mem s U → (V.mem s L ↔ (V.mem s S ∧ (∃ t, V.mem t D ∧ (∀ h, V.mem h n → ((¬ h = i) → (∃ x, V.mem
  x U ∧ (V.atPair s h x ∧ V.atPair t h x))))))))

theorem Project_code (n S D i L : Nat) :
    codesIn (fun V U r => Project V U
      (r n) (r S) (r D) (r i) (r L)) := by
  exact changeCode
     (ciAll (ciIff (ciMem 0 (L+1)) (ciAnd (ciMem 0 (S+1)) (ciBex (D+1) (ciBall (n+2) (ciImp (ciNot (ciEq 0
     (i+3))) (ciSome (ciAnd (ciEntry 3 1 0) (ciEntry 2 1 0)))))))))
    (fun _ _ _ => Iff.rfl)

def Family (V : ZFCModel.{0})
    (U n S R PS PR H : V.obj) : Prop :=
  ((∀ d, V.mem d PS → (∀ e, V.mem e PR → (∀ i, V.mem i n → (∀ j, V.mem j n → (((Equality V U S d i j ∧
  Equality V U R e i j) ∨ (Membership V U S d i j ∧ Membership V U R e i j)) → V.atPair H d e))))) ∧ ((∀
  d, V.mem d PS → (∀ e, V.mem e PR → (∀ l, V.mem l PS → (∀ r, V.mem r PR → (V.atPair H d e → (Minus V U S
  d l → (Minus V U R e r → V.atPair H l r))))))) ∧ ((∀ d, V.mem d PS → (∀ e, V.mem e PR → (∀ l, V.mem l PS
  → (∀ r, V.mem r PR → (∀ p, V.mem p PS → (∀ q, V.mem q PR → (V.atPair H d e → (V.atPair H l r → (Meet V U
  d l p → (Meet V U e r q → V.atPair H p q)))))))))) ∧ (∀ d, V.mem d PS → (∀ e, V.mem e PR → (∀ l, V.mem l
  PS → (∀ r, V.mem r PR → (∀ i, V.mem i n → (V.atPair H d e → (Project V U n S d i l → (Project V U n R e
  i r → V.atPair H l r)))))))))))

theorem Family_code (n S R PS PR H : Nat) :
    codesIn (fun V U r => Family V U
      (r n) (r S) (r R) (r PS) (r PR) (r H)) := by
  exact changeCode
     (ciAnd (ciBall PS (ciBall (PR+1) (ciBall (n+2) (ciBall (n+3) (ciImp (ciOr (ciAnd (Equality_code (S+4)
     3 1 0) (Equality_code (R+4) 2 1 0)) (ciAnd (Membership_code (S+4) 3 1 0) (Membership_code (R+4) 2 1
     0))) (ciEntry (H+4) 3 2)))))) (ciAnd (ciBall PS (ciBall (PR+1) (ciBall (PS+2) (ciBall (PR+3) (ciImp
     (ciEntry (H+4) 3 2) (ciImp (Minus_code (S+4) 3 1) (ciImp (Minus_code (R+4) 2 0) (ciEntry (H+4) 1
     0)))))))) (ciAnd (ciBall PS (ciBall (PR+1) (ciBall (PS+2) (ciBall (PR+3) (ciBall (PS+4) (ciBall
     (PR+5) (ciImp (ciEntry (H+6) 5 4) (ciImp (ciEntry (H+6) 3 2) (ciImp (Meet_code 5 3 1) (ciImp
     (Meet_code 4 2 0) (ciEntry (H+6) 1 0))))))))))) (ciBall PS (ciBall (PR+1) (ciBall (PS+2) (ciBall
     (PR+3) (ciBall (n+4) (ciImp (ciEntry (H+5) 4 3) (ciImp (Project_code (n+5) (S+5) 4 0 2) (ciImp
     (Project_code (n+5) (R+5) 3 0 1) (ciEntry (H+5) 2 1))))))))))))
    (fun _ _ _ => Iff.rfl)

/-- An internal closed family at each arity, using the operations from IU13B1Elementary. All paired rows in it agree along the map. -/
def ElementaryAt (V : ZFCModel.{0})
    (U Ω X Y j : V.obj) : Prop :=
  (V.Map j X Y ∧ (Injective V U X Y j ∧ (∀ n, V.mem n Ω → (∃ S, V.mem S U ∧ (∃ R, V.mem R U ∧ (∃ PS, V.mem
  PS U ∧ (∃ PR, V.mem PR U ∧ (∃ H, V.mem H U ∧ (Support V U n X S ∧ (Support V U n Y R ∧ (ScopedPower V U
  S PS ∧ (ScopedPower V U R PR ∧ (Family V U n S R PS PR H ∧ (∀ d, V.mem d PS → (∀ e, V.mem e PR → (∀ s,
  V.mem s S → (∀ t, V.mem t R → (V.atPair H d e → (Pointwise V U n X Y j s t → (V.mem s d ↔ V.mem t
  e))))))))))))))))))))

theorem ElementaryAt_code (Ω X Y j : Nat) :
    codesIn (fun V U r => ElementaryAt V U
      (r Ω) (r X) (r Y) (r j)) := by
  exact changeCode
     (ciAnd (ciMap j X Y) (ciAnd (Injective_code X Y j) (ciBall Ω (ciSome (ciSome (ciSome (ciSome (ciSome
     (ciAnd (Support_code 5 (X+6) 4) (ciAnd (Support_code 5 (Y+6) 3) (ciAnd (ScopedPower_code 4 2) (ciAnd
     (ScopedPower_code 3 1) (ciAnd (Family_code 5 4 3 2 1 0) (ciBall 2 (ciBall 2 (ciBall 6 (ciBall 6
     (ciImp (ciEntry 4 3 2) (ciImp (Pointwise_code 9 (X+10) (Y+10) (j+10) 1 0) (ciIff (ciMem 1 3) (ciMem 0
     2)))))))))))))))))))))
    (fun _ _ _ => Iff.rfl)

def ShortEmbedding (V : ZFCModel.{0})
    (U Ω K A T P c : V.obj) : Prop :=
  (∃ j, V.mem j U ∧ (ElementaryAt V U Ω A T j ∧ (∀ x, V.mem x A → (∀ y, V.mem y T → (V.atPair j x y ↔
  ConstantValue V U K P c x y)))))

theorem ShortEmbedding_code (Ω K A T P c : Nat) :
    codesIn (fun V U r => ShortEmbedding V U
      (r Ω) (r K) (r A) (r T) (r P) (r c)) := by
  exact changeCode
     (ciSome (ciAnd (ElementaryAt_code (Ω+1) (A+1) (T+1) 0) (ciBall (A+1) (ciBall (T+2) (ciIff (ciEntry 2
     1 0) (ConstantValue_code (K+3) (P+3) (c+3) 1 0))))))
    (fun _ _ _ => Iff.rfl)

end IU13B1.RankClock.Rule5.Scope

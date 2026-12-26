import InternalDouchaGroupTable16410

/-! First-order recognition of the native bi-invariant pseudometric
tests, with a separate literal point-separation test. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000

namespace IU16410.DouchaRoster
open ZFCModel
variable {M : ZFCModel.{0}}

def CutFinite (M : ZFCModel.{0}) (A g ω zeroCode : M.obj) : Prop :=
  ∀ x y, M.mem x A → M.mem y A →
    ∃ a b, IsRadius M ω zeroCode a b ∧ CutTest M g x y a b

def CutUpper (M : ZFCModel.{0}) (A g ω zeroCode : M.obj) : Prop :=
  ∀ x y a b c d, M.mem x A → M.mem y A →
    IsRadius M ω zeroCode a b → IsRadius M ω zeroCode c d →
    Compare M a b c d → CutTest M g x y a b → CutTest M g x y c d

def CutRounded (M : ZFCModel.{0}) (A g ω zeroCode : M.obj) : Prop :=
  ∀ x y a b, M.mem x A → M.mem y A → IsRadius M ω zeroCode a b → CutTest M g x y a b →
    ∃ c d, IsRadius M ω zeroCode c d ∧ Compare M c d a b ∧
      ¬Compare M a b c d ∧ CutTest M g x y c d

def CutDiag (M : ZFCModel.{0}) (A g ω zeroCode : M.obj) : Prop :=
  ∀ x a b, M.mem x A → IsRadius M ω zeroCode a b → CutTest M g x x a b

def CutSymm (M : ZFCModel.{0}) (A g ω zeroCode : M.obj) : Prop :=
  ∀ x y a b, M.mem x A → M.mem y A → IsRadius M ω zeroCode a b →
    CutTest M g x y a b → CutTest M g y x a b

def CutTriangle (M : ZFCModel.{0}) (A g ω zeroCode one : M.obj) : Prop :=
  ∀ x y z a b c d e f, M.mem x A → M.mem y A → M.mem z A →
    IsRadius M ω zeroCode a b → IsRadius M ω zeroCode c d → IsRadius M ω zeroCode e f →
    Add M zeroCode one a b c d e f → CutTest M g x y a b → CutTest M g y z c d → CutTest M g x z e f

def CutLeft (M : ZFCModel.{0}) (A m g ω zeroCode : M.obj) : Prop :=
  ∀ h x y u v a b, M.mem h A → M.mem x A → M.mem y A →
    MulValues M m h x u → MulValues M m h y v → IsRadius M ω zeroCode a b →
    (CutTest M g x y a b ↔ CutTest M g u v a b)

def CutRight (M : ZFCModel.{0}) (A m g ω zeroCode : M.obj) : Prop :=
  ∀ h x y u v a b, M.mem h A → M.mem x A → M.mem y A →
    MulValues M m x h u → MulValues M m y h v → IsRadius M ω zeroCode a b →
    (CutTest M g x y a b ↔ CutTest M g u v a b)

def CutSeparates (M : ZFCModel.{0}) (A g ω zeroCode one : M.obj) : Prop :=
  ∀ x y, M.mem x A → M.mem y A → x ≠ y →
    ∃ a b c d, IsRadius M ω zeroCode a b ∧ IsRadius M ω zeroCode c d ∧
      Add M zeroCode one a b a b c d ∧ ¬CutTest M g x y c d

def RawBiPseudo (M : ZFCModel.{0}) (A m g ω zeroCode one : M.obj) : Prop :=
  CutFinite M A g ω zeroCode ∧ CutUpper M A g ω zeroCode ∧ CutRounded M A g ω zeroCode ∧
  CutDiag M A g ω zeroCode ∧ CutSymm M A g ω zeroCode ∧ CutTriangle M A g ω zeroCode one ∧
  CutLeft M A m g ω zeroCode ∧ CutRight M A m g ω zeroCode

theorem dCutSeparates (M : ZFCModel.{0}) (A g ω zeroCode one : Nat) :
    M.D (fun u => CutSeparates M (u A) (u g) (u ω) (u zeroCode) (u one)) := by
  unfold CutSeparates
  repeat first | apply dCutTest | apply dIsRadius | apply dAdd | apply D.atom |
    apply D.equal | apply D.both | apply D.neg | apply D.some | apply D.every | apply D.imp

theorem dRawBiPseudo (M : ZFCModel.{0}) (A m g ω zeroCode one : Nat) :
    M.D (fun u => RawBiPseudo M (u A) (u m) (u g) (u ω) (u zeroCode) (u one)) := by
  unfold RawBiPseudo CutFinite CutUpper CutRounded CutDiag CutSymm CutTriangle CutLeft CutRight
  repeat first | apply dCutTest | apply dIsRadius | apply dCompare | apply dAdd |
    apply dMulValues | apply D.atom | apply D.equal | apply D.both | apply D.iff |
    apply D.neg | apply D.some | apply D.every | apply D.imp

theorem radius_valid (q : Radius M) : IsRadius M M.omega M.empty q.num q.den :=
  ⟨q.numNat,q.denNat,q.numPos,q.denPos⟩

def actual_radius {a b : M.obj} (h : IsRadius M M.omega M.empty a b) : Radius M :=
  ⟨a,b,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

/-- The literal chart already used by BiMetric yields the real
internally recognized pseudometric table, with faithful separation. -/
theorem raw_of_bimetric {G : GroupCode M} {t d : M.obj} (B : BiMetric G t d) :
    RawBiPseudo M G.carrier G.mul d M.omega M.empty M.one ∧
      CutSeparates M G.carrier d M.omega M.empty M.one := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro x y hx hy
    obtain ⟨q,h⟩ := B.finite x y hx hy
    exact ⟨q.num,q.den,radius_valid q,(cut_test_iff q _ _ _).mpr h⟩
  · intro x y a b c e hx hy hab hce le cut
    let q := actual_radius hab
    let r := actual_radius hce
    exact (cut_test_iff r _ _ _).mpr
      (B.upper x y hx hy q r ((compare_iff q r).mp le) ((cut_test_iff q _ _ _).mp cut))
  · intro x y a b hx hy hab cut
    let q := actual_radius hab
    obtain ⟨r,le,no,ev⟩ := B.rounded x y hx hy q ((cut_test_iff q _ _ _).mp cut)
    exact ⟨r.num,r.den,radius_valid r,(compare_iff r q).mpr le,fun h => no ((compare_iff q r).mp h),
      (cut_test_iff r _ _ _).mpr ev⟩
  · intro x a b hx hab
    let q := actual_radius hab
    exact (cut_test_iff q _ _ _).mpr (B.diag x hx q)
  · intro x y a b hx hy hab cut
    let q := actual_radius hab
    exact (cut_test_iff q _ _ _).mpr (B.symm x y hx hy q ((cut_test_iff q _ _ _).mp cut))
  · intro x y z a b c d' e f hx hy hz hab hcd hef sum l r
    let q := actual_radius hab
    let p := actual_radius hcd
    let u := actual_radius hef
    exact (cut_test_iff u _ _ _).mpr (B.triangle x y z hx hy hz q p u ((add_iff q p u).mp sum)
      ((cut_test_iff q _ _ _).mp l) ((cut_test_iff p _ _ _).mp r))
  · intro a x y u v c e ha hx hy p q ce
    let r := actual_radius ce
    have u' := (mul_values_iff G ha hx).mp p
    have v' := (mul_values_iff G ha hy).mp q
    rw [← u',← v']
    exact (cut_test_iff r _ _ _).trans ((B.left a x y ha hx hy r).trans (cut_test_iff r _ _ _).symm)
  · intro a x y u v c e ha hx hy p q ce
    let r := actual_radius ce
    have u' := (mul_values_iff G hx ha).mp p
    have v' := (mul_values_iff G hy ha).mp q
    rw [← u',← v']
    exact (cut_test_iff r _ _ _).trans ((B.right a x y ha hx hy r).trans (cut_test_iff r _ _ _).symm)
  · intro x y hx hy ne
    obtain ⟨q,r,s,no⟩ := B.separates x y hx hy ne
    exact ⟨q.num,q.den,r.num,r.den,radius_valid q,radius_valid r,(add_iff q q r).mpr s,
      fun h => no ((cut_test_iff r _ _ _).mp h)⟩

end IU16410.DouchaRoster
#print axioms IU16410.DouchaRoster.dRawBiPseudo
#print axioms IU16410.DouchaRoster.dCutSeparates
#print axioms IU16410.DouchaRoster.raw_of_bimetric

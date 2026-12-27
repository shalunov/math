import DiagramBound16410

/-! Prefixes are actual graphs on the literal signed subalphabet. A
label at i retains all tests on generators up to and including i. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 33000000
namespace IU16410.DouchaMixed
open FreeWord ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {A k i d b x y t : M.obj}

def Over (M : ZFCModel.{0}) (A w : M.obj) : Prop :=
  ∀ n l j a z s, w = M.ordered n l → M.atPair l j a → a = M.ordered z s → M.mem z A

theorem dOver (M : ZFCModel.{0}) (A w : Nat) :
    M.D (fun e => Over M (e A) (e w)) := by
  unfold Over
  sets16410

theorem over_iff (T : SignedGroupChart M k) (S : SignedGroupChart M A) (sub : M.sub A k)
    (hx : M.mem x T.group.carrier) : Over M A x ↔ M.mem x S.group.carrier := by
  obtain ⟨n,l,rfl,hw,W,red⟩ := (T.word_iff _).mp hx
  rw [S.word_iff,base_word_code_iff S.signed T.signed sub hw W red]
  constructor
  · intro h j a _ hit
    obtain ⟨z,s,_,hs,rfl⟩ := (T.signed.letters _).mp (pair_domain W hit).2
    exact (S.signed.letters _).mpr ⟨_,_,h _ _ _ _ _ _ rfl hit rfl,hs,rfl⟩
  intro h m r j a z s eq hit e
  obtain ⟨rfl,rfl⟩ := ordered_inj eq
  exact ((literal_signed_letter_iff S.signed).mp (e ▸ h _ _ (pair_domain W hit).1 hit)).1

def TestOver (M : ZFCModel.{0}) (A t : M.obj) : Prop :=
  ∀ p r x y, t = M.ordered p r → p = M.ordered x y → Over M A x ∧ Over M A y

theorem dTestOver (M : ZFCModel.{0}) (A t : Nat) :
    M.D (fun e => TestOver M (e A) (e t)) := by
  unfold TestOver
  repeat first | apply dOver | apply D.orderedEq | apply D.every | apply D.imp | apply D.both

theorem test_over_iff {q : M.obj} :
    TestOver M A (M.ordered (M.ordered x y) q) ↔ Over M A x ∧ Over M A y := by
  refine ⟨fun h => h _ _ _ _ rfl rfl,?_⟩
  intro h p r u v e a
  obtain ⟨rfl,rfl⟩ := ordered_inj e
  obtain ⟨rfl,rfl⟩ := ordered_inj a
  exact h

def Slice (M : ZFCModel.{0}) (A d b : M.obj) : Prop :=
  ∀ t, M.mem t b ↔ M.mem t d ∧ TestOver M A t

theorem dSlice (M : ZFCModel.{0}) (A d b : Nat) :
    M.D (fun e => Slice M (e A) (e d) (e b)) := by
  unfold Slice
  repeat first | apply dTestOver | apply D.every | apply D.atom | apply D.iff | apply D.both

theorem slice_exists (M : ZFCModel.{0}) (A d : M.obj) : ∃ b, Slice M A d b :=
  M.cut d (M.env A) (fun e => TestOver M (e 1) (e 0)) (dTestOver M 1 0)

theorem slice_domain (T : SignedGroupChart M k) (S : SignedGroupChart M A)
    (sub : M.sub A k) (H : ExactDomain T.group d) (p : Slice M A d b) : ExactDomain S.group b := by
  intro z hz
  obtain ⟨a,u⟩ := (p z).mp hz
  obtain ⟨x,y,hx,hy,q,rfl⟩ := H _ a
  have both := test_over_iff.mp u
  exact ⟨x,y,(over_iff T S sub hx).mp both.1,(over_iff T S sub hy).mp both.2,q,rfl⟩

theorem slice_metric (T : SignedGroupChart M k) (S : SignedGroupChart M A)
    (sub : M.sub A k) (H : MetricCuts T.group d) (p : Slice M A d b) :
    MetricCuts S.group b ∧ ∀ x y, M.mem x S.group.carrier → M.mem y S.group.carrier →
      ∀ q : Radius M, q.small b x y ↔ q.small d x y := by
  obtain ⟨f,E,r⟩ := signed_chart_inclusion S T sub
  have I : LiteralInclusion S.group T.group f := ⟨E,r⟩
  have read (x y) (hx : M.mem x S.group.carrier) (hy : M.mem y S.group.carrier) (q : Radius M) :
      q.small b x y ↔ q.small d x y := by
    have h := (test_over_iff (q := rc q)).mpr
      ⟨(over_iff T S sub (I.sub _ hx)).mpr hx,(over_iff T S sub (I.sub _ hy)).mpr hy⟩
    exact (p _).trans (and_iff_left h)
  obtain ⟨_,_,cuts,m⟩ := pull_cuts H E.1
  refine ⟨metric_cuts_congr cuts ?_,read⟩
  intro x y hx hy q
  rw [read _ _ hx hy,m _ _ hx hy,r _ hx,r _ hy]

theorem over_mono {B : M.obj} (sub : M.sub A B) (h : TestOver M A t) : TestOver M B t := by
  intro p r x y e k
  obtain ⟨u,v⟩ := h _ _ _ _ e k
  exact ⟨fun _ _ _ _ _ _ a b c => sub _ (u _ _ _ _ _ _ a b c),
    fun _ _ _ _ _ _ a b c => sub _ (v _ _ _ _ _ _ a b c)⟩

theorem slice_nested {B a : M.obj} (sub : M.sub A B) (u : Slice M A d a) (v : Slice M B d b) :
    Slice M A b a := by
  intro z
  rw [u,v]
  exact ⟨fun h => ⟨⟨h.1,over_mono sub h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

theorem slice_unique {a : M.obj} (u : Slice M A d a) (v : Slice M A d b) : a = b :=
  M.laws.ext _ _ (fun z => (u z).trans (v z).symm)
end IU16410.DouchaMixed

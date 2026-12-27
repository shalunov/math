import InternalChain16410

/-! A bounded first-order predicate for pseudometric diagrams on actual
subalphabets, expressed using the multiplication table of the union. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 31000000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {A W k F V h m g d : M.obj}

theorem change_table {a b : M.obj}
    (same : ∀ x y z, M.mem x A → M.mem y A → (MulValues M a x y z ↔ MulValues M b x y z))
    (r : RawBiPseudo M A a d M.omega M.empty M.one) :
    RawBiPseudo M A b d M.omega M.empty M.one := by
  obtain ⟨i,u,l,o,s,t,p,q⟩ := r
  refine ⟨i,u,l,o,s,t,?_,?_⟩
  · intro c x y v w n j hc hx hy a b
    exact p c x y v w n j hc hx hy ((same _ _ _ hc hx).mpr a) ((same _ _ _ hc hy).mpr b)
  intro c x y v w n j hc hx hy a b
  exact q c x y v w n j hc hx hy ((same _ _ _ hx hc).mpr a) ((same _ _ _ hy hc).mpr b)

def RawChart (M : ZFCModel.{0}) (U mul A d o z one : M.obj) : Prop :=
  ∃ V, (∀ x, M.mem x V ↔ M.mem x U ∧ Over M A x) ∧
    RawDomain M V d o z ∧ RawBiPseudo M V mul d o z one

theorem dRawChart (M : ZFCModel.{0}) (U mul A d o z one : Nat) :
    M.D (fun s => RawChart M (s U) (s mul) (s A) (s d) (s o) (s z) (s one)) := by
  unfold RawChart
  repeat first | apply dRawDomain | apply dRawBiPseudo | apply dOver | apply D.some |
    apply D.atom | apply D.both | apply D.iff | apply D.every

theorem raw_chart_iff (U : SignedGroupChart M W) (S : SignedGroupChart M A) (sub : M.sub A W) :
    RawChart M U.group.carrier U.group.mul A d M.omega M.empty M.one ↔
    ExactDomain S.group d ∧ MetricCuts S.group d := by
  obtain ⟨inc,mul⟩ := chart_inc S U sub
  have read (x) : M.mem x S.group.carrier ↔ M.mem x U.group.carrier ∧ Over M A x :=
    ⟨fun a => ⟨inc _ a,(over_iff U S sub (inc _ a)).mpr a⟩,
     fun a => (over_iff U S sub a.1).mp a.2⟩
  have eq (x y v) (hx : M.mem x S.group.carrier) (hy : M.mem y S.group.carrier) :
      MulValues M S.group.mul x y v ↔ MulValues M U.group.mul x y v := by
    rw [mul_values_iff S.group hx hy,mul_values_iff U.group (inc _ hx) (inc _ hy),mul x y hx hy]
  constructor
  · rintro ⟨V,r,t,p⟩
    have same := M.laws.ext V S.group.carrier (fun x => (r x).trans (read x).symm)
    subst V
    exact ⟨domain_iff.mp t,metric_cuts_of_raw (change_table (fun x y v hx hy => (eq x y v hx hy).symm) p)⟩
  exact fun ⟨t,p⟩ => ⟨_,read,domain_iff.mpr t,change_table eq (raw_of_cuts p)⟩

def RawBranch (M : ZFCModel.{0}) (k W d f : M.obj) : Prop :=
  M.Map f k W ∧ ∀ i x, M.mem i k → M.atPair f i x → LabelAt M d i x

theorem dRawBranch (M : ZFCModel.{0}) (k W d f : Nat) :
    M.D (fun s => RawBranch M (s k) (s W) (s d) (s f)) := by
  unfold RawBranch
  repeat first | apply dLabelAt | apply D.graph | apply D.atPair | apply D.imp |
    apply D.atom | apply D.both | apply D.every

theorem raw_branch_iff {f : M.obj} : RawBranch M k W d f ↔ Branch M k W d f :=
  ⟨fun ⟨v,r⟩ => ⟨v,fun _ hi => r _ _ hi (v.2 _ hi).2⟩,
   fun b => ⟨b.graph,fun i _ hi p => (map_at b.graph p) ▸ b.read i hi⟩⟩

def RawClosed (M : ZFCModel.{0}) (k W F A : M.obj) : Prop :=
  ∀ d f i j x y, M.mem d F → RawBranch M k W d f → M.mem i k → M.mem j i →
    M.atPair f i x → M.atPair f j y → M.mem x A → M.mem y A

theorem dRawClosed (M : ZFCModel.{0}) (k W F A : Nat) :
    M.D (fun s => RawClosed M (s k) (s W) (s F) (s A)) := by
  unfold RawClosed
  repeat first | apply dRawBranch | apply D.every | apply D.imp | apply D.atPair | apply D.atom

theorem raw_closed_iff (hk : M.Ordinal k) : RawClosed M k W F A ↔ ClosedLabels M k W F A := by
  constructor
  · intro c d f h b i j hi ji hit
    exact c _ _ _ _ _ _ h (raw_branch_iff.mpr b) hi ji (b.graph.2 _ hi).2
      (b.graph.2 _ (hk.1 _ hi _ ji)).2 hit
  intro c d f i j x y hd r hi ji a b hit
  have B := raw_branch_iff.mp r
  rw [← map_at B.graph b]
  exact c _ _ hd B _ _ hi ji ((map_at B.graph a).symm ▸ hit)

def RawMatch (M : ZFCModel.{0}) (k W F U h A d o z : M.obj) : Prop :=
  ∀ e f X x y v w i j, M.mem e F → RawBranch M k W e f → Image M k f X →
    M.mem x U → M.mem y U → Over M A x → Over M A y → Over M X x → Over M X y →
    M.atPair h x v → M.atPair h y w → IsRadius M o z i j →
    (CutTest M d x y i j ↔ CutTest M e v w i j)

theorem dRawMatch (M : ZFCModel.{0}) (k W F U h A d o z : Nat) :
    M.D (fun s => RawMatch M (s k) (s W) (s F) (s U) (s h) (s A) (s d) (s o) (s z)) := by
  unfold RawMatch
  repeat first | apply dRawBranch | apply dImage | apply dOver | apply dCutTest | apply dIsRadius |
    apply D.every | apply D.imp | apply D.atPair | apply D.atom | apply D.iff

def Matches (U : SignedGroupChart M W) (k F h A d : M.obj) : Prop :=
  ∀ e f X, M.mem e F → Branch M k W e f → Image M k f X →
    ∀ x y, M.mem x U.group.carrier → M.mem y U.group.carrier →
      Over M A x → Over M A y → Over M X x → Over M X y →
      ∀ q : Radius M, q.small d x y ↔ q.small e (M.app h x) (M.app h y)

theorem raw_match_iff (U : SignedGroupChart M W) (H : M.Map h U.group.carrier V) :
    RawMatch M k W F U.group.carrier h A d M.omega M.empty ↔ Matches U k F h A d := by
  constructor
  · intro r e f X he b u x y hx hy ax ay bx by' q
    exact (cut_test_iff q _ _ _).symm.trans ((r _ _ _ _ _ _ _ _ _ he (raw_branch_iff.mpr b) u
      hx hy ax ay bx by' (H.2 _ hx).2 (H.2 _ hy).2 (radius_valid q)).trans (cut_test_iff q _ _ _))
  intro r e f X x y v w i j he b u hx hy ax ay bx by' a c rad
  rw [← map_at H a,← map_at H c]
  let q := actual_radius rad
  exact (cut_test_iff q _ _ _).trans ((r _ _ _ he (raw_branch_iff.mp b) u x y hx hy ax ay bx by' q).trans
    (cut_test_iff q _ _ _).symm)

structure PartialDiagram (U : SignedGroupChart M W) (k F h A d : M.obj) : Prop where
  sub : M.sub A W
  closed : ClosedLabels M k W F A
  chart : RawChart M U.group.carrier U.group.mul A d M.omega M.empty M.one
  matchOn : Matches U k F h A d

theorem partial_set (U : SignedGroupChart M W) (hk : M.Ordinal k) (H : M.Map h U.group.carrier V)
    (F : M.obj) : ∃ S, ∀ s, M.mem s S ↔ ∃ A d, s = M.ordered A d ∧ PartialDiagram U k F h A d := by
  obtain ⟨D,space,_⟩ := cut_space U.group
  obtain ⟨P,p⟩ := M.cartesian (M.power W) D
  let env := push k (push W (push F (push U.group.carrier (push U.group.mul
    (push h (push M.omega (push M.empty (M.env M.one))))))))
  obtain ⟨S,r⟩ := M.cut P env
    (fun s => ∃ A d, s 0 = M.ordered A d ∧ RawClosed M (s 1) (s 2) (s 3) A ∧
      RawChart M (s 4) (s 5) A d (s 7) (s 8) (s 9) ∧ RawMatch M (s 1) (s 2) (s 3) (s 4) (s 6) A d (s 7) (s 8))
    (by repeat first | apply dRawClosed | apply dRawChart | apply dRawMatch | apply ZFCModel.D.some | apply ZFCModel.D.both | apply ZFCModel.D.orderedEq)
  refine ⟨S,?_⟩
  intro s
  rw [r]
  constructor
  · rintro ⟨a,A,d,rfl,c,b,m⟩
    obtain ⟨_,_,a,_,eq⟩ := (p _).mp a
    obtain ⟨rfl,rfl⟩ := ordered_inj eq
    exact ⟨_,_,rfl,(M.laws.power_spec _ _).mp a,(raw_closed_iff hk).mp c,b,(raw_match_iff U H).mp m⟩
  rintro ⟨A,d,rfl,c⟩
  obtain ⟨T⟩ := signed_chart_exists A
  have typed := ((raw_chart_iff U T c.sub).mp c.chart).1
  have inc := (chart_inc T U c.sub).1
  have dom : ExactDomain U.group d := by
    intro z hz
    obtain ⟨_,_,x,y,q,e⟩ := typed _ hz
    exact ⟨_,_,inc _ x,inc _ y,q,e⟩
  exact ⟨(p _).mpr ⟨_,_,(M.laws.power_spec _ _).mpr c.sub,(space _).mpr dom,rfl⟩,A,d,rfl,
    (raw_closed_iff hk).mpr c.closed,c.chart,(raw_match_iff U H).mpr c.matchOn⟩
end IU16410.DouchaMixed

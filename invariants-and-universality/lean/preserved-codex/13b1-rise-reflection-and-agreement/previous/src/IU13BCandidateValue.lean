import IU13BShortLocal
import GroundRankStages16410

namespace IU13B.ModelBT.Wadge.Projective.Candidate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
variable {M : ZFCModel.{0}} {D E F G H I J R S T U A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1500000

/-! A certificate can describe just a predecessor-closed part of a
countable relation. No external recursion on its possibly ill-founded
presentation is used, even for the uniqueness proof. -/
def Founded (M : ZFCModel.{0}) (R : M.obj) :=
  ∀ D, M.sub D M.omega → (∃ i, M.mem i D) →
    ∃ i, M.mem i D ∧ ∀ j, M.mem j D → ¬M.atPair R j i

def Step (M : ZFCModel.{0}) (o R f i x : M.obj) :=
  (∀ j, M.mem j o → M.atPair R j i → ∃ y, M.atPair f j y ∧ M.mem y x) ∧
  ∀ y, M.mem y x → ∃ j, M.mem j o ∧ M.atPair R j i ∧ M.atPair f j y

def Cert (M : ZFCModel.{0}) (o R f : M.obj) :=
  ∀ i x, M.mem i o → M.atPair f i x → Step M o R f i x

def Val (M : ZFCModel.{0}) (o R i x : M.obj) :=
  ∃ f, Cert M o R f ∧ M.atPair f i x

theorem dVal (M : ZFCModel.{0}) (o R i x : Nat) :
    M.D (fun s => Val M (s o) (s R) (s i) (s x)) := by
  unfold Val Cert Step
  int16410

theorem Val.children (v : Val M M.omega R i x) (hi : M.mem i M.omega) :
    (∀ j, M.mem j M.omega → M.atPair R j i → ∃ y, Val M M.omega R j y ∧ M.mem y x) ∧
    ∀ y, M.mem y x → ∃ j, M.mem j M.omega ∧ M.atPair R j i ∧ Val M M.omega R j y := by
  obtain ⟨f,h,t⟩ := v
  obtain ⟨a,b⟩ := h i x hi t
  constructor
  · intro j hj r
    obtain ⟨y,k,u⟩ := a j hj r
    exact ⟨y,⟨_,h,k⟩,u⟩
  intro y m
  obtain ⟨j,hj,r,k⟩ := b y m
  exact ⟨j,hj,r,_,h,k⟩

theorem unique (l : Founded M R) (hi : M.mem i M.omega)
    (p : Val M M.omega R i x) (q : Val M M.omega R i y) : x = y := by
  obtain ⟨B,b⟩ := M.cut M.omega (push M.omega (M.env R))
    (fun s => ∃ a c, Val M (s 1) (s 2) (s 0) a ∧ Val M (s 1) (s 2) (s 0) c ∧ ¬a = c)
    (by repeat first | apply dVal | apply ZFCModel.D.equal | apply ZFCModel.D.neg |
      apply ZFCModel.D.some | apply ZFCModel.D.both)
  change ∀ j, M.mem j B ↔ M.mem j M.omega ∧ ∃ a c,
    Val M M.omega R j a ∧ Val M M.omega R j c ∧ ¬a = c at b
  apply Classical.byContradiction
  intro bad
  obtain ⟨j,hj,t⟩ := l B (fun _ h => ((b _).mp h).1) ⟨i,(b _).mpr ⟨hi,x,y,p,q,bad⟩⟩
  obtain ⟨jω,a,c,ha,hc,no⟩ := (b _).mp hj
  have sub {u v} (hu : Val M M.omega R j u) (hv : Val M M.omega R j v) : M.sub u v := by
    intro z hz
    obtain ⟨k,hk,r,s⟩ := (hu.children jω).2 _ hz
    obtain ⟨w,g,m⟩ := (hv.children jω).1 _ hk r
    have eq : w = z := Classical.byContradiction fun ne =>
      t k ((b k).mpr ⟨hk,w,z,g,s,ne⟩) r
    exact eq ▸ m
  exact no (M.laws.ext a c fun z => ⟨sub ha hc z,sub hc ha z⟩)

end IU13B.ModelBT.Wadge.Projective.Candidate

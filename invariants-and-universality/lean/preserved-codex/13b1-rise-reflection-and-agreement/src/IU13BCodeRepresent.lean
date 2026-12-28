import IU13BCodeOpen
import IU13BCandidateComplete

namespace IU13B.ModelBT.Wadge.Projective.SyntaxTree
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU16410.ZFCModel.Bank13B2
open Line.Lz
variable {M E : ZFCModel.{0}} {o X U V A B D H R T Y W P J S Z F K L : M.obj}
  {a b c d e f g h i j k l m n r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


/-- A real codes the membership diagram of the transitive set and
points at the index of the root. No external satisfaction predicate. -/
def Network (M : ZFCModel.{0}) (o h t g u r R i : M.obj) :=
  M.mem i o ∧ Candidate.Bit M h g r u i ∧
  (∀ j k, M.mem j o → M.mem k o →
    (M.atPair R j k ↔ Candidate.Bit M h t r j k)) ∧
  (∀ D, M.sub D o → (∃ j, M.mem j D) →
    ∃ j, M.mem j D ∧ ∀ k, M.mem k D → ¬M.atPair R k j)

def Represents (M : ZFCModel.{0}) (o X h t g u r U : M.obj) :=
  ∃ R i a, Network M o h t g u r R i ∧ Candidate.Val M o R i a ∧ Val M o X a U

theorem dRepresents (M : ZFCModel.{0}) (o X h t g u r U : Nat) :
    M.D (fun s => Represents M (s o) (s X) (s h) (s t) (s g) (s u) (s r) (s U)) := by
  unfold Represents
  apply ZFCModel.D.some
  apply ZFCModel.D.some
  apply ZFCModel.D.some
  apply ZFCModel.D.both
  · unfold Network Candidate.Bit Candidate.Slot
    int16410
  apply ZFCModel.D.both
  · apply Candidate.dVal
  apply dVal

theorem value (z : CollapseOf M M.omega R f H) (p : M.atPair f i a) :
    Candidate.Val M M.omega R i a := by
  refine ⟨f,?_,p⟩
  intro j y m k
  constructor
  · intro b n r
    exact ⟨_,(z.1.2 _ n).2,(z.2.2.2 _ _ _ _ n m (z.1.2 _ n).2 k).mp r⟩
  intro x w
  obtain ⟨b,n,c⟩ := z.2.1 _ (z.2.2.1 _ (pair_domain z.1 k).2 _ w)
  exact ⟨b,n,(z.2.2.2 _ _ _ _ n m c k).mpr w,c⟩

theorem encode (p : Pairing M h) (l : Candidate.Tags M t s g u v)
    (m : Good M M.omega X U) : ∃ r, real M r ∧ Represents M M.omega X h t g u r U := by
  obtain ⟨T,k,a,b,_,w⟩ := m
  obtain ⟨f,z,o⟩ := onto_of_small k.2.1 ⟨_,b⟩
  obtain ⟨i,n,e⟩ := o _ b
  obtain ⟨r,d,c⟩ := Candidate.writes p l z (M.singleton i) M.empty
  obtain ⟨R,q⟩ := Candidate.decode M h t r
  have y := Candidate.encoder_collapse q c k.1 z o
  have j := (c.args _ n).1.mp ((M.laws.pair_spec i i i).mpr (.inl rfl))
  exact ⟨r,d,R,i,a,⟨n,j,q.2,Candidate.founded_of_collapse y⟩,
    value y (e ▸ (z.2 _ n).2),w⟩

end IU13B.ModelBT.Wadge.Projective.SyntaxTree

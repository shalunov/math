import IU13BCertMatrix
import IU13BLzSmall

namespace IU13B.ModelBT.Wadge.Projective.SyntaxTree
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU16410.ZFCModel.Bank13B2
open Line.Lz
variable {M E : ZFCModel.{0}} {o X U V A B D H R T Y W P J S Z F K L : M.obj}
  {a b c d e f g h i j k l m n r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


/-- A natural leaf asks one digit. Every other set is a NOR gate,
with omega ignored as a marker. Steps are positive in the assignment
relation, so partial certificates can be joined. -/
def Step (M : ZFCModel.{0}) (o X F a U : M.obj) :=
  M.sub U X ∧ (M.mem a o → ∀ x, M.mem x X → (M.mem x U ↔ M.mem a x)) ∧
  (¬M.mem a o →
    (∀ b, M.mem b a → ¬b = o → ∃ V, M.atPair F b V ∧ ∀ x, M.mem x U → ¬M.mem x V) ∧
    ∀ x, M.mem x X → ¬M.mem x U → ∃ b V, M.mem b a ∧ ¬b = o ∧ M.atPair F b V ∧ M.mem x V)

def Cert (M : ZFCModel.{0}) (o X F : M.obj) :=
  ∀ a U, M.atPair F a U → Step M o X F a U

def Val (M : ZFCModel.{0}) (o X a U : M.obj) :=
  ∃ F, Cert M o X F ∧ M.atPair F a U

theorem dVal (M : ZFCModel.{0}) (o X a U : Nat) :
    M.D (fun s => Val M (s o) (s X) (s a) (s U)) := by
  unfold Val Cert Step
  int16410

theorem smaller (p : Val M o X a U) : M.sub U X := by
  obtain ⟨F,m,k⟩ := p
  exact (m _ _ k).1

theorem Step.mono (p : Step M o X F a U)
    (e : ∀ b, M.mem b a → ∀ V, M.atPair F b V → M.atPair H b V) : Step M o X H a U := by
  refine ⟨p.1,p.2.1,fun n => ⟨?_,?_⟩⟩
  · intro b h t
    obtain ⟨V,i,j⟩ := (p.2.2 n).1 _ h t
    exact ⟨V,e _ h _ i,j⟩
  intro x h k
  obtain ⟨b,V,d,l,i,j⟩ := (p.2.2 n).2 _ h k
  exact ⟨b,V,d,l,e _ d _ i,j⟩

theorem attach (h : Cert M o X F) (p : Step M o X F a U) : Val M o X a U := by
  let G := M.adjoin F (M.ordered a U)
  refine ⟨G,?_,(M.adjoin_iff _ _ _).mpr (.inr rfl)⟩
  intro b V i
  have q : Step M o X F b V := by
    rcases (M.adjoin_iff _ _ _).mp i with j|j
    · exact h _ _ j
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) j
    exact p
  exact q.mono (fun _ _ _ k => (M.adjoin_iff _ _ _).mpr (.inl k))

end IU13B.ModelBT.Wadge.Projective.SyntaxTree

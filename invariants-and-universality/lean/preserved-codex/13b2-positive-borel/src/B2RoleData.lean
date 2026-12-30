import B2ActualChoices
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}

/-- The game used on the positive side has a leading dummy bit.
    Both views use the original opponent and their actual shift. -/
def dropped (V : ZFCModel.{0}) (d : V.obj) :=
  V.Map d (C V) (C V) ∧ ∀ x, V.mem x (C V) → DropBit V x (V.app d x)

theorem responseData.after_padding {tasks : Set (copyRequest V)}
    {tree : V.obj → V.obj → V.obj} (h : responseData V tasks γ tree)
    (b : branchAnswers V tasks) (q : dropped V d)
    (l : ∀ x y, V.mem x (C V) → V.mem y (C V) →
      treePass V γ (tree x y) → V.atPair R y (V.app d x)) :
    leadWinsOn V (V.atPair R) := by
  obtain ⟨g,c,s⟩ := h.respond b
  obtain ⟨pad,m,p⟩ := zeroPad_exists V
  obtain ⟨f,u,e⟩ := internal_real_compose m c.1
  refine ⟨f,⟨u,?_⟩,?_⟩
  · intro n i x y v w t
    rw [e _ v,e _ w]
    exact c.2 _ i _ _ (m.2 _ v).1 (m.2 _ w).1 ((p _ v).agrees i (p _ w) t)
  intro y z
  have a := (m.2 _ z).1
  have v := l _ _ a (c.1.2 _ a).1 (s _ a)
  rw [(p _ z).drops z (q.1.2 _ a).1 (q.2 _ a)] at v
  rw [e _ z]
  exact v

theorem challengeData.after_drop {tree : V.obj → V.obj → V.obj}
    {positive : V.obj → V.obj → Prop} (h : challengeData V D F γ tree) (m : moveAlphabet V D F)
    (q : dropped V d) (l : ∀ x y, V.mem x (C V) → V.mem y (C V) →
      positive y (V.app d x) → treePass V γ (tree x y)) :
    replyWinsOn V (fun x y => ¬positive x y) := by
  obtain ⟨f,c,s⟩ := h.lead m
  obtain ⟨g,u,e⟩ := internal_real_compose c.1 q.1
  refine ⟨g,⟨u,?_⟩,?_⟩
  · intro n k x y a b r
    rw [e _ a,e _ b,q.2 _ (c.1.2 _ a).1 _ k,q.2 _ (c.1.2 _ b).1 _ k]
    exact c.2 _ (V.laws.infinity.1.2 _ k) _ _ a b r
  intro x a v
  rw [e _ a] at v
  exact s _ a (l _ _ (c.1.2 _ a).1 a v)


end IU13B2.Dyadic.InternalTree.Loom

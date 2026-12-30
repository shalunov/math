import B2FiniteIncidence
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

/-- Local tests at one finite word or at a word and a one-letter
    extension. No branch or real-coded opponent occurs in these tests. -/
structure finiteChallenge (V : ZFCModel.{0}) (γ T R F P I d K H L : V.obj) : Prop where
  levels : ∃ A, V.Map T V.omega A
  tree : levelTree V γ T
  initial : ∀ w, wordAt V γ T V.empty w →
    ∃ α, V.mem α H ∧ V.atPair K (V.ordered w (V.app F (V.app I V.empty))) α
  shrink : ∀ i w n α, wordAt V γ T i w → V.mem n V.omega → V.mem α H →
    V.atPair K (V.ordered w (V.app F (V.app I n))) α →
    ∃ β, V.mem β α ∧ V.mem β H ∧ V.atPair L (V.ordered w n) β
  extendMove : ∀ i w u n β, wordAt V γ T i w → wordAt V γ T (V.succ i) u → V.sub w u →
    V.mem n V.omega → V.mem β H → V.atPair L (V.ordered w n) β →
    ∀ b, V.mem b V.omega → ∃ e, V.mem e V.omega ∧ V.mem b e ∧
      (∀ j, V.mem j e → V.mem (V.app d (V.app F j)) (V.app d (V.app F e))) ∧
      V.atPair K (V.ordered u (V.app F e)) β ∧
      (∀ k, V.mem k V.omega → (n = k ∨ V.mem n k) →
        V.mem (V.app d (V.app F (V.app I k))) (V.app d (V.app F e)) →
        V.atPair R (V.app P (V.succ k)) (V.app F e))

theorem finiteChallenge.avoid (h : finiteChallenge V γ T R F P I d K H L)
    (p : choiceRun V R F P I d) (m : V.Map F V.omega D) : ¬ treePass V γ T := by
  rintro ⟨f,fm,t⟩
  obtain ⟨_,a⟩ := h.levels
  obtain ⟨Z,z⟩ := wordIncidence.graph V T f K D H
  obtain ⟨Y,y⟩ := wordIncidence.graph V T f L V.omega H
  have ready : ∀ i, V.mem i V.omega → V.mem (V.app F (V.app I i)) D :=
    fun _ q => (m.2 _ (p.indices.2 _ q).1).1
  have b : witnessMoves V R F P I d Z H Y := by
    constructor
    · obtain ⟨w,o,k⟩ := t _ V.laws.infinity.1.1
      obtain ⟨α,u,r⟩ := h.initial _ o
      exact ⟨α,u,(z.2 _ _ (ready _ V.laws.infinity.1.1) u).mpr
        ((wordIncidence.read a h.tree).mpr ⟨_,w,o,k,r⟩)⟩
    · intro n α l c b
      obtain ⟨i,w,o,k,r⟩ := (wordIncidence.read a h.tree).mp
        ((z.2 _ _ (ready _ l) c).mp b)
      obtain ⟨β,d,u,v⟩ := h.shrink _ _ _ _ o l c r
      exact ⟨β,d,u,(y.2 _ _ l u).mpr ((wordIncidence.read a h.tree).mpr ⟨_,w,o,k,v⟩)⟩
    intro n β l c b q qw
    obtain ⟨i,w,o,k,r⟩ := (wordIncidence.read a h.tree).mp ((y.2 _ _ l c).mp b)
    obtain ⟨u,g,v⟩ := t _ (V.laws.infinity.1.2 _ o.1)
    have s := words_on_branch fm o k g v ((V.mem_succ _ _).mpr (.inr rfl))
    obtain ⟨e,ew,qe,d,j,x⟩ := h.extendMove _ _ _ _ _ o g s l c r _ qw
    exact ⟨e,ew,qe,d,(z.2 _ _ (m.2 _ ew).1 c).mpr
      ((wordIncidence.read a h.tree).mpr ⟨_,u,g,v,j⟩),x⟩
  exact b.excluded p m


end IU13B2.Dyadic.InternalTree.Loom

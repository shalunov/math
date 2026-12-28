import IU13BCausalCompare

namespace IU13B1.Causal
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}
variable {δ : Rule}

def Votes (V : ZFCModel.{0}) (δ : Rule) (a D K B : V.obj) :=
  ∀ z, V.mem z B ↔ V.mem z K ∧ ∃ i v, z = V.ordered i v ∧ V.mem i D ∧
    ∃ X, Solves V δ a K (V.succ i) X ∧ V.mem z X

theorem votes (h : Express δ) (V : ZFCModel.{0}) (a D K : V.obj) :
    ∃ B, Votes V δ a D K B := by
  have f (x y i z : Nat) : V.D (fun s => Solves V δ (s x) (s y) (V.succ (s i)) (s z)) := by
    apply ZFCModel.D.congr (P := fun s => ∃ c, c = V.succ (s i) ∧ Solves V δ (s x) (s y) c (s z))
    · apply ZFCModel.D.some
      apply ZFCModel.D.both
      · apply ZFCModel.D.succEq
      exact localD (solvesF h (x+1) (y+1) 0 (z+1)) V
    exact fun _ => ⟨by rintro ⟨_,rfl,u⟩; exact u,fun u => ⟨_,rfl,u⟩⟩
  exact V.cut K (push D (push a (V.env K)))
    (fun s => ∃ i v, s 0 = V.ordered i v ∧ V.mem i (s 1) ∧
      ∃ X, Solves V δ (s 2) (s 3) (V.succ i) X ∧ V.mem (s 0) X) (by
        apply ZFCModel.D.some
        apply ZFCModel.D.some
        apply ZFCModel.D.both
        · int16410
        apply ZFCModel.D.both
        · int16410
        apply ZFCModel.D.some
        apply ZFCModel.D.both
        · apply f
        int16410)

theorem agrees (p : Prior V δ a D K) (o : V.Ordinal D)
    (h : Votes V δ a D K B) (s : Solves V δ a K c U) (tc : V.isTrans c)
    (iD : V.mem i D) (ic : V.mem i c) (v : V.obj) :
    V.atPair B i v ↔ V.atPair U i v := by
  have ii := (V.mem_succ i i).mpr (.inr rfl)
  constructor
  · intro m
    obtain ⟨_,_,_,e,_,X,r,k⟩ := (h _).mp m
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    exact (compare p o r (Large.next_ordinal (ord_mem o iD)).1 s tc iD ii ic _).mp k
  intro m
  refine (h _).mpr ⟨s.1 _ m,i,v,rfl,iD,U,⟨s.1,?_⟩,m⟩
  intro j m
  rcases (V.mem_succ _ _).mp m with l|rfl
  · exact s.2 _ (tc _ ic _ l)
  exact s.2 _ ic

end IU13B1.Causal

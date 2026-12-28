import TreePool
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
namespace SyntaxAll
theorem pool_countable [Countable V.obj] {ψ : Formula} (j : Describes Graph ψ) :
    ClosedOrder V ψ V.omega V.empty := by
  intro P E r X R d p x y t v l m
  obtain ⟨O,B,rfl,rfl⟩ := realize r
  have u := (B.valid p).mp v
  apply (interpret_iff B _ _ u).mpr
  apply forced_not _ _ u
  intro G g hp
  obtain ⟨A⟩ := stock_exists (extension B g)
  obtain ⟨W,c⟩ := clean_exists A
  have val := pooled B g d W.edges (fun _ _ _ w b n =>
    evaluated B g j n w b W.edges (graph_clean A W c))
  have i := (W.edge _ _).mp (edge_test B g hp val l)
  have k := (W.edge _ _).mp (edge_test B g hp val m)
  apply (holds_entry (extension B g).toSets (g.name ∘ Arg V R x t)
    (extension B g).laws 0 1 2).mpr
  change (extension B g).atPair (g.name R) (g.name x) (g.name t)
  rw [val]
  exact (W.edge _ _).mpr (i.trans k)

theorem lift_pool (V : ZFCModel.{0}) (ψ : Formula)
    (t : ∀ M : ZFCModel.{0}, Countable M.obj → ClosedOrder M ψ M.omega M.empty) :
    ClosedOrder V ψ V.omega V.empty := by
  let H : ZFCModel.{0} := ⟨IU11121.Hull.small V.toSets,IU11121.Hull.laws V.toSets V.laws⟩
  have c : Countable H.obj := Set.countable_range (fun i => IU11121.Hull.run V.toSets i 0)
  obtain ⟨φ,h⟩ := closedF ψ
  let s := push H.omega (H.env H.empty)
  exact (h V (fun i => (s i).val)).mp
    ((IU11121.Hull.holds V.toSets φ s).mp ((h H s).mpr (t H c)))

theorem pool_law (V : ZFCModel.{0}) {ψ : Formula} (j : Describes Graph ψ) :
    ClosedOrder V ψ V.omega V.empty := lift_pool V ψ (fun _ c => by exact pool_countable j)

def Usable (V : ZFCModel.{0}) (ψ : Formula) (P E w b a : V.obj) :=
  V.Ordinal a ∧ ∃ X y, RankStage V a X ∧ V.mem y X ∧ Single V ψ P E w b y

def Chosen (V : ZFCModel.{0}) (ψ : Formula) (P E w b R : V.obj) :=
  ∃ a X, V.Ordinal a ∧ RankStage V a X ∧ Pool V ψ P E w b X R ∧
    ∀ i, V.mem i a → ¬ Usable V ψ P E w b i

theorem dUsable (V : ZFCModel.{0}) (ψ : Formula) (P E w b a : Nat) :
    V.D (fun s => Usable V ψ (s P) (s E) (s w) (s b) (s a)) := by
  unfold Usable
  repeat first | apply dRankOrdinal | apply dRankStage | apply dSingle | apply D.atom
               | apply D.both | apply D.some

theorem dPool (V : ZFCModel.{0}) (ψ : Formula) (P E w b X R : Nat) :
    V.D (fun s => Pool V ψ (s P) (s E) (s w) (s b) (s X) (s R)) := by
  obtain ⟨_,h⟩ := poolF ψ P E w b X R
  exact ⟨_,h V⟩

theorem dChosen (V : ZFCModel.{0}) (ψ : Formula) (P E w b R : Nat) :
    V.D (fun s => Chosen V ψ (s P) (s E) (s w) (s b) (s R)) := by
  unfold Chosen
  repeat first | apply dRankOrdinal | apply dRankStage | apply dPool | apply dUsable | apply D.atom
               | apply D.both | apply D.some | apply D.every | apply D.neg | apply D.imp
end SyntaxAll

end IU13B2.Dyadic.InternalTree

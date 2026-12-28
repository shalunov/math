import RiseSwitch
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax

theorem graph_mapF (f x y : Nat) : Uniform (fun M s => M.Map (s f) (s x) (s y)) := by
  apply SyntaxAll.change (P₀ := fun M s => FunctionOn M (s f) (s x) (s y))
  · unfold FunctionOn
    packetFO
  exact fun _ _ => function_on

theorem stageSizeF (a H : Nat) : Uniform (fun M s => RankStage M (s a) (s H)) := by
  apply SyntaxAll.change (P₀ := fun M s => ∀ x, M.mem x (s H) ↔ Fragment.Hereditary M (s a) x)
  · unfold Fragment.Hereditary Sets.isTrans
    repeat first | apply cardF | apply subF | apply memF | apply SyntaxAll.cond | apply toF
                 | apply con | apply allF | apply exF
  intro V s
  exact forall_congr' fun _ => iff_congr Iff.rfl stage_iff.symm

theorem patchF (φ ψ : Formula) : Uniform (fun M s => PatchLaw M φ ψ (s 0) (s 1)) := by
  unfold PatchLaw PatchReady Screen Switch Presented Sets.Ordinal Sets.isTrans
    SyntaxAll.test anti Bank13B2.common
  repeat first | apply stageSizeF | apply graph_mapF | apply poolF | apply argF | apply belongsF
               | apply SyntaxAll.entryF | apply memF | apply eqF | apply subF | apply toF
               | apply con | apply dis | apply allF | apply exF

theorem patch_law (V : ZFCModel.{0}) (i : Describes Condition φ₀)
    (j : Describes SyntaxAll.Graph ψ₀) : PatchLaw V φ₀ ψ₀ V.omega V.empty := by
  let H : ZFCModel.{0} := ⟨IU11121.Hull.small V.toSets,IU11121.Hull.laws V.toSets V.laws⟩
  have c : Countable H.obj := Set.countable_range (fun i => IU11121.Hull.run V.toSets i 0)
  obtain ⟨φ,h⟩ := patchF φ₀ ψ₀
  let s := push H.omega (H.env H.empty)
  exact (h V (fun i => (s i).val)).mp
    ((IU11121.Hull.holds V.toSets φ s).mp ((h H s).mpr (try_switch (V := H) i j)))

end IU13B2.Dyadic.InternalTree.Rise

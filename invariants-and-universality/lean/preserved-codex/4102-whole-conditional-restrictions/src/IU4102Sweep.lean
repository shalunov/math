import IU4102Turn

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101FiniteBasis IU4101SignedBasis IU4101SingleMatching
open IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101MatchingCertificate
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101FiniteTreeExtension IU4101ClosedShapeCode
open IU4101NumericBorel IU4101CoreRequestSequence IU4101SignedDemandRoster IU4101SortedDemandClosure IU4101Fusion IU4101Lock IU4102.Native Classical
noncomputable section
namespace IU4102Physical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
variable {I z o e N₀ X Y Z U V₀ V₁ D₀ D₁ x y z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : M.obj}
variable {w v t d r n l m : N M}
open IU4101LimitActualPath IU4101FrozenAncestors IU4101ClosedPathFreeze IU4101ContinuationDenseLean
open IU4101PhysicalFreeze IU4101TwoSortStage IU4101LimitLocation
variable {s : Setting M} {n₀ n₁ b : N M}
variable (g : Start s)

theorem reflPre (w : N M) : Pre w w := ⟨IU823FO.refl _,fun _ _ => rfl⟩

theorem sweepWords {P : N M → N M → Prop} {f : Fn M}
    (code : ∀ {Γ : Type u} {A : Ctx M Γ} {w v : Γ → N M}, Num A w → Num A v →
      D A (fun a => P (w a) (v a))) (df : MapCode f) (init : P w v)
    (advance : ∀ i u t : N M, i < b → Pre w u → Pre v t → P u t → Visited f u i →
      ¬ TargetUsed u (f i) →
      ∃ x y, Pre u x ∧ Pre t y ∧ P x y ∧ TargetUsed x (f i)) :
    ∃ x y, Pre w x ∧ Pre v y ∧ P x y ∧ Visited f x b := by
  let h (i : N M) := i ≤ b → ∃ x y, Pre w x ∧ Pre v y ∧ P x y ∧ Visited f x i
  have proof : D (base M) (fun a => h (asN M a)) := by
    let i := Num.norm (V.root M)
    apply D.imp (i.le (Num.const b))
    apply D.exN
    apply D.exN
    let x := (Num.norm (V.last (base M))).up
    let y := Num.norm (V.last (base M).up)
    exact (D.pre (Num.const w) x).and ((D.pre (Num.const v) y).and
      ((code x y).and (visited_code df x i.up.up)))
  have start : h 0 := fun _ => ⟨w,v,reflPre _,reflPre _,init,fun j hj => (lt0 j hj).elim⟩
  have step (i : N M) (prev : h i) : h (S i) := by
    intro le
    have ib := tll (next i) le
    obtain ⟨u,t,p,q,ok,a⟩ := prev (le_of_lt ib)
    have ex : ∃ x y, Pre u x ∧ Pre t y ∧ P x y ∧ TargetUsed x (f i) := by
      by_cases seen : TargetUsed u (f i)
      · exact ⟨u,t,reflPre _,reflPre _,ok,seen⟩
      exact advance i u t ib p q ok a seen
    obtain ⟨x,y,l,r,d,hv⟩ := ex
    refine ⟨x,y,structural_prefix_trans p l,structural_prefix_trans q r,d,?_⟩
    intro j jh
    rcases ltS.mp jh with rfl|lt
    · exact hv
    exact use_mono l (a j lt)
  exact D.ind (r:=h) proof start step b (IU823FO.refl _)

def Start.CanInsert (Y Z : M.obj) (n₀ n₁ : N M) :=
  ∀ w v r l, g.Ready Y Z n₀ n₁ w v → active s.P r → ¬ TargetUsed w (cp r l) →
    IU4101AddressedFreshMatch.Covered s.P s.L s.W w r l → Rungs s.P s.L s.W Y n₀ w r l →
    ∃ u t, Pre w u ∧ Pre v t ∧ g.Ready Y Z n₀ n₁ u t ∧ TargetUsed u (cp r l)

#print axioms sweepWords
end IU4102Physical

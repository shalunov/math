import B2ActualRankAnswers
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
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {tasks : Set (copyRequest V)} {D' F' d' : N₀.obj}

def rankObjection (V : ZFCModel.{0}) (tasks : Set (copyRequest V)) (d γ T U : V.obj) :=
  failedResponse V tasks γ (fun x y => sectionLevels V T y (V.app d x)) ∨
  failedResponse V tasks γ (sectionLevels V U)

theorem pairedArenas.rank_test
    (h : pairedArenas V N₀ tasks d γ T U D' F' d' (ι.j γ) (ι.j T) (ι.j U))
    (s : signedTrees V R γ T U) (m : moveAlphabet N₀ D' F')
    (q : dropped V d) (q' : dropped N₀ d') (l : ∀ j ∈ tasks, properDiagram j) :
    won V R ∨ rankObjection V tasks d γ T U ∨ collision ι γ T U := by
  by_cases z : ∀ j ∈ tasks, ¬gameRank j
  · have h' : pairedArenas V N₀ (playedRequests V) d γ T U D' F' d'
        (ι.j γ) (ι.j T) (ι.j U) := ⟨h.1.normalize l z,h.2.normalize l z⟩
    exact (h'.win_or_collision s (played_answers V) m q q').imp id Or.inr
  rcases h.1.translate with r|r
  · rcases r.produce l with ⟨g,c,t⟩|b
    · obtain ⟨pad,a,p⟩ := zeroPad_exists V
      obtain ⟨f,u,e⟩ := internal_real_compose a c.1
      refine .inl (.inl ⟨f,⟨u,?_⟩,?_⟩)
      · intro n i x y v w j
        rw [e _ v,e _ w]
        exact c.2 _ i _ _ (a.2 _ v).1 (a.2 _ w).1 ((p _ v).agrees i (p _ w) j)
      intro y v
      have k := (a.2 _ v).1
      have b := (s.positive _ _ (c.1.2 _ k).1 (q.1.2 _ k).1).mp
        (sectionLevels.passes.mp (t _ k))
      rw [(p _ v).drops v (q.1.2 _ k).1 (q.2 _ k)] at b
      rw [e _ v]
      exact b
    exact .inr (.inl (.inl b))
  rcases h.2.translate with a|a
  · rcases a.produce l with ⟨g,c,t⟩|b
    · exact .inl (.inr ⟨g,c,fun _ v => (s.negative _ _ v (c.1.2 _ v).1).mp
        (sectionLevels.passes.mp (t _ v))⟩)
    exact .inr (.inl (.inr b))
  obtain ⟨g,c,t⟩ := r.after_drop (positive := fun x y =>
    treePass N₀ (ι.j γ) (sectionLevels N₀ (ι.j T) x y)) m q' (fun _ _ _ _ v => v)
  obtain ⟨f,e,u⟩ := a.lead m
  obtain ⟨x,y,i,j,b,v⟩ := internal_strategies_meet e c
  have pos z k := fun w => t z k (sectionLevels.passes.mpr w)
  have neg z k := fun w => u z k (sectionLevels.passes.mpr w)
  exact .inr (.inr ⟨f,g,x,y,e,c,neg,pos,b,v,s.gap ι i j (v ▸ pos x i) (b ▸ neg y j)⟩)

end IU13B2.Dyadic.InternalTree.Loom

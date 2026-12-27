import IU11122ConditionPatch

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

variable {ord : Forcing.Order V.toSets} (P : Presentation ord)

/-- One graph on the checked old domain in every generic. It agrees
with the unrestricted name under p, and is identically zero elsewhere. -/
def PatchedOldName (p S τ w : V.obj) :=
  ∀ {G : Set V.obj} (gen : Generic ord G),
    let M := extension P gen
    let ι := check P gen
    ∃ Y, M.Map (gen.name w) (ι S) Y ∧ (∀ y, M.mem y Y ↔ SignedCut M y) ∧
      (p ∈ G → ∀ i, V.mem i S → M.app (gen.name w) (ι i) = M.app (gen.name τ) (ι i)) ∧
      (p ∉ G → ∀ i, M.mem i (ι S) → ZeroCut M (M.app (gen.name w) i))

theorem patched_old_name (hs : ∀ i, V.mem i S ↔ SignedCut V i) (tot : FullGraphBelow P p τ) :
    ∃ w, GraphBelow P p S w ∧ PatchedOldName P p S τ w := by
  obtain ⟨σ,gt,app⟩ := old_domain_name P hs tot
  obtain ⟨o,mo,zero⟩ := projection_zero hs
  obtain ⟨f,mf,cf⟩ := repeat_value S mo
  obtain ⟨u,lab⟩ := labels_total V P.carrier f
  obtain ⟨w,rule⟩ := switch_name P p σ u
  have patch : PatchedOldName P p S τ w := by
    intro G gen
    dsimp only
    obtain ⟨yes,no⟩ := switch_name_read P gen rule
    by_cases gp : p ∈ G
    · obtain ⟨Y,m,hy⟩ := gt gen gp
      rw [yes gp]
      exact ⟨Y,m,hy,app gen,fun ng => (ng gp).elim⟩
    rw [no gp,← check_eq P gen lab]
    obtain ⟨I,_,hi,_,_⟩ := make_interval (extension P gen)
    obtain ⟨Y,hy⟩ := signed_space hi
    refine ⟨Y,signed_map_check P gen hs hy mf,hy,fun g => (gp g).elim,?_⟩
    intro _ i mi
    obtain ⟨a,ma,rfl⟩ := (old_members P gen S i).mp mi
    rw [check_app P gen mf ma,cf a ma]
    exact checked_zero_cut P gen zero
  refine ⟨w,?_,patch⟩
  intro G gen _
  obtain ⟨Y,m,hy,_⟩ := patch gen
  exact ⟨Y,m,hy⟩

end
end IU11122

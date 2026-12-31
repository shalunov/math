import MartinLR.RankStops

/-! The actual remaining alternatives for the unjoined LR criterion.
No projection estimate or infinite grid conclusion is assumed here. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal (Cofinal AboveJump cone_cofinal)
open FirstJump.Minima.Internal (LexLE RandomMinimum EffectivelyClosed uniform_of_le vanLambalgen)
noncomputable section
namespace MartinLR
open Classical Computes Hyp
universe u
variable {M : Model.{u}} {x a m o K B : Real M} {P : Real M → Prop} {F : Real M → M.obj}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {y z t r A : Real M} {Γ : Type u} {C : Ctx M Γ} {X Y : Γ → Real M}
open FirstJump.Minima.Internal (evenPart oddPart even_join odd_join)
open FirstJump.Internal.Shifted (AE Regular Names present ShiftEq AdjoinsAE NearFull)
open RR.Internal.Chart RR.Internal.Consumer
variable {b s v : Real M} {i j n w : N M}
open FirstJump.Internal.Shifted (Adjoins fair_adjoining joined_shift regular_ae joined_presentations
  presentD presentVarD regularD random_adjoin ae_swap BiRegion)
open Weighted (Ranked FiniteCost)
open FirstJump.Internal.Shifted (regularVarD nearFullD DefCollection Selected InCollection select_degree)
variable {Z U T L R : Γ → Real M} {I : Γ → N M} {G : Γ → Fn M}
open FirstJump.Internal.Shifted (Codes sectionAt)
open FirstJump.Internal (Above Shared)

/-- The section family can be supplied after this implication is
applied. This permits different simultaneous majorant constructions. -/
def OrderedBranch (F : Real M → M.obj) (k : Full K) :=
  OnCone (Preserves F) ∧ Cofinal (RankedAt (RankOrder K) F) ∧
  OnCone (fun x => TLe K x ∧ FreshAt K F x) ∧
  (∃ E i g, Codes E ∧
    Selected (InCollection F (AdmissibleRank (suffixOrder k) (sectionAt E)) i) g) ∧
  ∀ L, BiRegion M L → (∀ b, ∃ B, Coordinates B ∧ L b B) →
    ∃ i g, Selected (InCollection F (AdmissibleRank (suffixOrder k) L) i) g

theorem ordered_branch (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (a : OnCone (Above F)) (p : OnCone (Preserves F)) (k : Full K)
    (c : Cofinal (RankedAt (RankOrder K) F)) : OrderedBranch F k := by
  have g := strict_of_ranks ad f a c
  have q := fresh_cone ad f k a p c
  exact ⟨p,c,q,concrete_selection ad dc f g p k q,
    fun _ d v => select_rank ad dc f g p k q d v⟩

/-- Entry for the stronger ordering statement, requiring no LR bound on
the output. -/
theorem ordering_case (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (a : OnCone (Above F)) (p : OnCone (Preserves F))
    (c : Cofinal (RankedAt HypOrder F)) :
    ∃ K, ∃ k : Full K, OrderedBranch F k := by
  obtain ⟨K,k,v⟩ := fixed_weights ad f c
  exact ⟨K,k,ordered_branch ad dc f a p k (cone_cofinal (cone_map v fun _ h => h.2))⟩

def ProjectedBranch (F : Real M → M.obj) (k : Full K) :=
  Cofinal (FixedCapture (Upper K) F) ∧
    ∃ H E i g β C τ μ, Recovery.ProjectionData F (suffixOrder k) H E i g β C τ μ

theorem adverse_cases (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (g : OnCone (Raises F)) (b : Cofinal (BoundedAt HYP F)) (n : ¬OnCone (AboveJump F)) :
    ∃ K, ∃ k : Full K, OnCone (BoundedAt (Upper K) F) ∧
      OnCone (fun x => ¬AboveJump F x) ∧ (ProjectedBranch F k ∨ OrderedBranch F k) := by
  obtain ⟨K,k,h,a,c|⟨p,u⟩⟩ := hyp_reduction ad dc f g b n
  · exact ⟨K,k,h,a,.inl ⟨c,captured_fields ad dc f g k c⟩⟩
  exact ⟨K,k,h,a,.inr (ordered_branch ad dc f (strict_above g) p k
    (often_map u fun _ => stream_order))⟩

/-- A disjunction with only the original hypotheses and the original
model-coded map. The adverse alternatives remain to be excluded. -/
theorem integrated (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (g : OnCone (Raises F)) (b : Cofinal (BoundedAt HYP F)) :
    (OnCone (AboveJump F) ∧ Cofinal (Shared F)) ∨
    ∃ K, ∃ k : Full K, OnCone (BoundedAt (Upper K) F) ∧
      OnCone (fun x => ¬AboveJump F x) ∧ (ProjectedBranch F k ∨ OrderedBranch F k) := by
  by_cases n : OnCone (AboveJump F)
  · exact .inl ⟨n,common_cofinal n⟩
  exact .inr (adverse_cases ad dc f g b n)

theorem integrated_graph (ad : AD M) (dc : DC M) {G : M.obj} (f : MapsDegrees M G)
    (g : ∃ b, ∀ x, TLe b x → ∀ A, read M G (degree x) = degree A → TLe x A ∧ ¬TLe A x)
    (b : PrintedBound HYP (pull M G)) :
    (∃ b, ∀ x, TLe b x → ∀ A, read M G (degree x) = degree A → TLe (jump x) A) ∨
      ∃ K, ∃ k : Full K, OnCone (fun x => ¬AboveJump (pull M G) x) ∧
        (ProjectedBranch (pull M G) k ∨ OrderedBranch (pull M G) k) := by
  have d := pull_degree f
  rcases integrated ad dc d ((strict_exact d).mpr g) ((bound_exact d).mpr b) with
    ⟨p,_⟩|⟨K,k,_,q,c⟩
  · exact .inl ((jump_exact d).mp p)
  exact .inr ⟨K,k,q,c⟩

end MartinLR

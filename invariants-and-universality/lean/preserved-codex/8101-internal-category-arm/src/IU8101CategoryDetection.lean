import IU8101SubproductEvent

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace Category
variable {X Dm C R E W O U L x y z t : M.obj} {h n m : N M}
open ProductSpace

theorem category_negative (ad : AD M) (p : CBER M X Dm C R E)
    (t : ¬ ∃ h, TailErgodic M X Dm E h) :
    ∃ A₀, M.sub A₀ (Q M X E M.omega) ∧
      Meager M X Dm C M.omega (Lift M X E (fun t => M.mem t A₀)) ∧
      ¬ Covered M X Dm C E (fun t => M.mem t A₀) := by
  obtain ⟨G,_,l⟩ := unbounded ad p t
  obtain ⟨U,u,k⟩ := regions p.codes E G
  obtain ⟨Y,D,r⟩ := restrict_open p.codes u
  obtain ⟨A₀,b⟩ := sep (Q M X E M.omega) (allSidesD X Dm C E G (V.root M))
  refine ⟨A₀,fun _ v => ((b _).mp v).1,(fresh ad p.codes l).mono
    (fun _ _ v => ((b _).mp v).2),fun h => ?_⟩
  exact r.obstruction ad k (h.mono (fun _ hx v => (b _).mpr ⟨hx,v⟩))

theorem category_converse (ad : AD M) (p : CBER M X Dm C R E) (a : AllCovered M X Dm C E) :
    ∃ h, TailErgodic M X Dm E h := by
  apply byContradiction
  intro t
  obtain ⟨U,u,l,v⟩ := category_negative ad p t
  exact v (a U u l)

/-- InvariantChoice, Finite detection, category reading in the given
model. Both the pointwise covering equivalence and every admissible
head hold on its original product of quotient sets. -/
theorem category_finite_detection (ad : AD M) (p : CBER M X Dm C R E) :
    (AllCovered M X Dm C E ↔ ∃ h, TailErgodic M X Dm E h) ∧
    ∀ h, TailErgodic M X Dm E h → ∀ U,
      M.sub U (Q M X E M.omega) → Measurable M X Dm C E U →
        ∃ H, HeadBorel M X Dm E h H ∧ Agrees M X Dm C E h (fun t => M.mem t U) H :=
  ⟨⟨category_converse ad p,fun ⟨_,e⟩ => (category_positive ad p e).1⟩,
    fun _ e => (category_positive ad p e).2⟩
end Category
end IU8101.FO

import IU881SurvivalCost
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc mul_one one_mul
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
open IU821FO (Level InCyl Cyl cyl_eq own agreeCyl pow size slice Region Local OpenAt)
open IU863.Labels
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4400000
set_option maxRecDepth 5100
variable {G B μ E X Y Z F L R T : M.obj} {p x z : Real M} {a n w k h l b : N M} {U : Real M}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M)
open Masking Vote Walsh
def lostVote (V z : Real M) (n : N M) (x : Real M) :=
  ¬Pass V 0 (Walsh.half M) n (join x z) (mask (join x z))

theorem lost_vote_code (V z : Real M) : tapeSequence M (lostVote V z) :=
  fun i x => (passD _ _ _ i (x.join (RV.const z)) (maskD (x.join (RV.const z)))).neg

theorem finite_vote_cost (p : NativeFair M μ) (e : smallWindow M μ U (sixth M))
    {V : Real M} (g : ∀ a, OpenAt V 0 a ↔ OpenAt U 0 (left a)) (z : Real M) (n : N M) :
    BTest M (lostVote V z n) ∧ amount M μ (tapeSet M (lostVote V z n)) ≤ density (fourth M) := by
  obtain ⟨m,u,w⟩ := width_all V 0 (Walsh.half M) n
  obtain ⟨C,c⟩ := out_word V 0 u
  obtain ⟨D,l⟩ := accept_word w
  obtain ⟨j,r⟩ := make_rule c l
  have b : 64 * costOut C m z ≤ Walsh.volume m := by
    apply section_cost p e
    intro a q
    have y := (g _).mp (IU821FO.stage_open _ ((c (join a z)).mp q))
    rwa [left_join] at y
  have t := Walsh.levels r b n (.inl rfl) 0
  have y : lostVote V z n = lose D m n 0 z := by
    funext x
    unfold lostVote lose
    rw [original,l n (.inl rfl)]
  rw [y]
  have v : Region M (lose D m n 0 z) := loseR _ _ _ _ _
  have a := loseL D m n 0 z
  exact ⟨event_local v a,cost_transfer p v a t⟩

theorem positive_survivors (p : NativeFair M μ) (e : smallWindow M μ U (sixth M))
    {V : Real M} (g : ∀ a, OpenAt V 0 a ↔ OpenAt U 0 (left a)) (z : Real M) :
    ∃ E, M.mem E (ActualBorel M) ∧ 15 ≤ 16 * amount M μ E ∧
      ∀ x : Real M, M.mem x.v E ↔ Always V 0 (Walsh.half M) (join x z) (mask (join x z)) := by
  have a := finite_vote_cost p e g z
  have r : tapeSequence M (lostVote V z) := lost_vote_code V z
  obtain ⟨f,b,t⟩ := tape_roster r (fun i => (a i).1.borel)
  have w := (actualBorel_sigma M).2.2.2 _ f
  have s : Increasing M (tapeRoster M (lostVote V z)) := by
    intro i j u x v
    rw [b,tapeSet_mem (a i).1.code] at v
    rw [b,tapeSet_mem (a j).1.code]
    exact ⟨v.1,fun h => v.2 (pass_mono u h)⟩
  have h := order_limit p w f s (fun x => by
    rw [rosterUnion_spec]
    exact ⟨And.right,fun ⟨i,q⟩ => ⟨((actualBorel_spec _).mp (f.2 _ i.ok)).1 _ q,i,q⟩⟩)
    (δ:=density (fourth M)) (fun i => by rw [b]; exact (a i).2)
  have c := (actualBorel_sigma M).2.1
  have l := amount_split p c w ((actualBorel_spec _).mp w).1
  rw [amount_top p] at l
  refine ⟨_,borel_diff_two c w,?_,fun x => ?_⟩
  · have q := fourth_density M
    grind only
  rw [clopenDiff_spec,and_iff_right (show M.mem x.v (IU882.C M) from (M.power_spec _ _).mpr x.sub),
    ← t,tapeSet_real (tape_ex (F:=lostVote V z) r)]
  exact ⟨fun v i => byContradiction (fun q => v ⟨i,q⟩),fun q ⟨i,v⟩ => v (q i)⟩
end IU881.Freeze.Block.Fourier

import IU881PosteriorLimit
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding

/-- Largest lower cut fitting in the available additive room. -/
def slackCut (M : Model.{u}) (L R : M.obj) :=
  M.sUnion (cut M (NumberCuts M) (fun x => M.sub (CutAdd M x L) R))

theorem slackV (a : V A f) (b : V A g) : V A (fun t => slackCut M (f t) (g t)) :=
  by
    have v : V A (fun t => cut M (NumberCuts M) (fun x => M.sub (CutAdd M x (f t)) (g t))) :=
      vcut (V.const _) (dsub (vCutOp false (V.last A) a.up) b.up)
    exact v.su

theorem slack_mem (L R x : M.obj) : M.mem x (slackCut M L R) ↔
    ∃ t, M.mem t (NumberCuts M) ∧ M.sub (CutAdd M t L) R ∧ M.mem x t := by
  rw [slackCut,M.union_spec]
  apply exists_congr
  intro t
  rw [mem_cut _ (dsub (vCutOp false (V.root M) (V.const L)) (V.const R)),and_assoc]

theorem slack_cut (L R : M.obj) : M.mem (slackCut M L R) (NumberCuts M) := by
  apply (numerical_cut_spec _).mpr
  refine ⟨?_,?_,?_⟩
  · intro x h
    obtain ⟨t,c,_,u⟩ := (slack_mem _ _ _).mp h
    exact ((numerical_cut_spec _).mp c).1 _ u
  · intro x y a b h
    obtain ⟨t,c,l,u⟩ := (slack_mem _ _ _).mp b
    exact (slack_mem _ _ _).mpr ⟨t,c,l,((numerical_cut_spec _).mp c).2.1 _ _ a u h⟩
  intro x h
  obtain ⟨t,c,l,u⟩ := (slack_mem _ _ _).mp h
  obtain ⟨y,v,z⟩ := ((numerical_cut_spec _).mp c).2.2 _ u
  exact ⟨y,(slack_mem _ _ _).mpr ⟨t,c,l,v⟩,z⟩

theorem slack_exact (l : M.mem L (NumberCuts M)) (r : M.mem R (NumberCuts M))
    (s : M.sub L R) (b : M.sub R (CutOne M)) :
    CutAdd M (slackCut M L R) L = R := by
  have c := slack_cut L R
  have y : M.sub (CutAdd M (slackCut M L R) L) R := by
    intro x u
    have e := qCode_read (((numerical_cut_spec _).mp (cutAdd_mem c l)).1 _ u)
    rw [← e] at u ⊢
    rcases (cutAdd_has c l _).mp u with h|h|⟨p,q,a,d,t⟩
    · obtain ⟨w,k,v,g⟩ := (slack_mem _ _ _).mp h
      exact v _ (cut_add_increasing k l _ g)
    · exact s _ h
    obtain ⟨w,k,v,g⟩ := (slack_mem _ _ _).mp a
    exact v _ ((cutAdd_has k l _).mpr (.inr (.inr ⟨p,q,g,d,t⟩)))
  apply eqSub y
  apply Classical.byContradiction
  intro no
  obtain ⟨q,v⟩ := reserve_gap r (cutAdd_mem c l) no
  have g := rationalCut_mem q
  rw [cut_add_assoc c l g,cutAdd_comm l g,← cut_add_assoc c g l] at v
  exact cut_not_absorb_positive c (subChain (cut_add_increasing c l) (subChain y b)) q
    (fun x a => (slack_mem _ _ _).mpr ⟨_,cutAdd_mem c g,v,a⟩)

def separationCut (M : Model.{u}) (L R : M.obj) :=
  if M.sub L R then slackCut M L R else slackCut M R L

theorem separationV (a : V A f) (b : V A g) :
    V A (fun t => separationCut M (f t) (g t)) :=
  V.ite (dsub a b) (slackV a b) (slackV b a)

theorem separation_cut (L R : M.obj) : M.mem (separationCut M L R) (NumberCuts M) := by
  unfold separationCut
  split <;> exact slack_cut _ _

theorem separation_bound (l : M.mem L (NumberCuts M)) (r : M.mem R (NumberCuts M))
    (a : M.sub L (CutOne M)) (b : M.sub R (CutOne M)) :
    M.sub (separationCut M L R) (CutOne M) := by
  unfold separationCut
  split
  · rename_i s
    have h := cut_add_increasing (slack_cut L R) l
    rw [slack_exact l r s b] at h
    exact subChain h b
  rename_i s
  have h := cut_add_increasing (slack_cut R L) r
  rw [slack_exact r l ((cut_comparable l r).resolve_left s) a] at h
  exact subChain h a

theorem slack_threshold (l : M.mem L (NumberCuts M)) (r : M.mem R (NumberCuts M))
    (a : M.sub L (CutOne M)) (b : M.sub R (CutOne M)) (s : M.sub L R) (q : QPos M) :
    cutHas (slackCut M L R) q ↔ ¬ M.sub R (CutAdd M (RationalCut M q) L) := by
  have u := cut_add_increasing (slack_cut L R) l
  rw [slack_exact l r s b] at u
  have t := nested_rail_test (slack_cut L R) l (subChain u b) a q
  rwa [slack_exact l r s b] at t

theorem UnitRail.separation (p : UnitRail M P) (q : UnitRail M Q) :
    UnitRail M (fun z => separationCut M (P z) (Q z)) := by
  refine ⟨⟨fun v => separationV (p.r.code v) (q.r.code v),fun _ => separation_cut _ _,fun t => ?_⟩,
    fun z => separation_bound (p.r.cut z) (q.r.cut z) (p.b z) (q.b z)⟩
  have v := fixedRails (rationalCut_mem t)
  have s := p.r.sub q.r
  apply BTest.borel
  apply ((s.conj (q.r.sub (v.add p.r)).neg).disj (s.neg.conj (p.r.sub (v.add q.r)).neg)).of_iff
  intro z
  by_cases u : M.sub (P z) (Q z)
  · simp only [separationCut,u,true_and,not_true_eq_false,false_and,or_false]
    exact (slack_threshold (p.r.cut z) (q.r.cut z) (p.b z) (q.b z) u t).symm
  simp only [separationCut,u,false_and,not_false_eq_true,true_and,false_or]
  exact (slack_threshold (q.r.cut z) (p.r.cut z) (q.b z) (p.b z)
    ((cut_comparable (p.r.cut z) (q.r.cut z)).resolve_left u) t).symm

end IU881.Freeze

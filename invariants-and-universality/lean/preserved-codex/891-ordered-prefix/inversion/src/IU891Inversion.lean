import IU891Tests

/-! Ordered matching, first inversion, manuscript lines 1483–1492.

X and Y are the outcome sets. S projects a source outcome to an earlier
prefix and a random block. T projects a target outcome to a random block
and a later category block. Neither projection changes the reduction F.
All sets, functions, and laws in the hypotheses are graphs or sets in M. -/
open IU16410 IU823FO IU881 Classical
noncomputable section
namespace IU891
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

def Almost (M : Model.{u}) (U : M.obj) (p : M.obj → Prop) :=
  ∃ A, M.mem A U ∧ ∀ x, M.mem x A → p x

structure SourceMarginal (M : Model.{u}) (X U S P W I a : M.obj) : Prop where
  parameters : lists M I a
  pref : ultra M P W
  project : Maps M X (sourceSpace M P I) S
  law : ∀ B, M.sub B (sourceSpace M P I) →
    (M.mem (pull M X S B) U ↔
      Almost M W (fun p => Fair M (fun z => M.mem (M.ordered p (vector M I a z)) B)))

structure TargetMarginal (M : Model.{u}) (Y V T J b : M.obj) : Prop where
  parameters : lists M J b
  project : Maps M Y (targetSpace M J) T
  law : ∀ B, M.sub B (targetSpace M J) →
    (M.mem (pull M Y T B) V ↔
      Fair M (fun z => IU882.Comeager M (fun y =>
        M.mem (M.ordered (vector M J b z) (IU882.cls y)) B)))

structure Realizes (M : Model.{u}) (X U Y V F : M.obj) : Prop where
  source : ultra M X U
  target : ultra M Y V
  graph : Maps M X Y F
  push : ∀ B, M.sub B Y → (M.mem B V ↔ M.mem (pull M X F B) U)

def Earlier (M : Model.{u}) (U S P F T : M.obj) :=
  ∃ h, Maps M P (IU882.Q M) h ∧ Almost M U (fun x =>
    second M (read M T (read M F x)) = read M h (first M (read M S x)))

def ComputesAt (M : Model.{u}) (S i F T j x : M.obj) :=
  below M (read M (second M (read M S x)) i)
    (read M (first M (read M T (read M F x))) j)

variable {X U S P W I a Y V T J b F i j : M.obj}

theorem Almost.both {p q : M.obj → Prop} (u : ultra M X U)
    (hp : Almost M U p) (hq : Almost M U q) : Almost M U (fun x => p x ∧ q x) := by
  obtain ⟨A,ha,h⟩ := hp
  obtain ⟨B,hb,k⟩ := hq
  refine ⟨_,u.2.2.2.2.1 A B ha hb,fun x hx => ?_⟩
  obtain ⟨m,n⟩ := (mem_cut A ((V.root M).mem (V.const B)) x).mp hx
  exact ⟨h _ m,k _ n⟩

theorem Almost.witness {p : M.obj → Prop} (u : ultra M X U)
    (h : Almost M U p) : ∃ x, M.mem x X ∧ p x := by
  obtain ⟨A,ha,g⟩ := h
  have s := (M.power_spec _ _).mp (u.1 _ ha)
  apply Classical.byContradiction
  intro e
  have t : A = M.empty := M.ext _ _ fun x =>
    ⟨fun hx => (e ⟨x,s _ hx,g _ hx⟩).elim,fun hx => (M.empty_spec _ hx).elim⟩
  exact u.2.2.1 (t ▸ ha)

theorem source_event (s : SourceMarginal M X U S P W I a) (hi : M.mem i I)
    {h : M.obj} (g : Maps M P (IU882.Q M) h) :
    Almost M U (fun x => M.mem (read M S x) (goodSource M P I i h)) := by
  have b := (s.law _ (source_sub P I i h)).mpr ⟨P,s.pref.2.1,full_source hi g a⟩
  exact ⟨_,b,fun x hx => ((mem_pull _ _ _ x).mp hx).2⟩

theorem target_event (r : Realizes M X U Y V F)
    (t : TargetMarginal M Y V T J b) (hj : M.mem j J) :
    Almost M U (fun x => M.mem (read M T (read M F x)) (goodTarget M J j)) := by
  have c := (t.law _ (target_sub J j)).mpr (full_target hj b)
  have d := (r.push _ (pull_sub Y T _)).mp c
  exact ⟨_,d,fun x hx => ((mem_pull _ _ _ _).mp ((mem_pull _ _ _ _).mp hx).2).2⟩

/-- When the category output factors through the earlier prefix, a later
source degree is almost surely not below the stated target degree. -/
theorem first_inversion (r : Realizes M X U Y V F)
    (s : SourceMarginal M X U S P W I a) (t : TargetMarginal M Y V T J b)
    (hi : M.mem i I) (hj : M.mem j J) (earlier : Earlier M U S P F T) :
    Almost M U (fun x => ¬ ComputesAt M S i F T j x) := by
  obtain ⟨h,graph,eq⟩ := earlier
  have g := Almost.both r.source (source_event s hi graph) (target_event r t hj)
  obtain ⟨A,ha,good⟩ := Almost.both r.source g eq
  refine ⟨A,ha,fun x hx => ?_⟩
  obtain ⟨⟨hs,ht⟩,he⟩ := good x hx
  exact incompatible hs ht he

/-- Same-map obstruction used with a computed position of the reduction.
The two laws may involve arbitrary other coordinates. -/
theorem no_first_inversion (r : Realizes M X U Y V F)
    (s : SourceMarginal M X U S P W I a) (t : TargetMarginal M Y V T J b)
    (hi : M.mem i I) (hj : M.mem j J)
    (computes : Almost M U (ComputesAt M S i F T j)) :
    ¬ Earlier M U S P F T := by
  intro e
  obtain ⟨_,_,h,k⟩ := Almost.witness r.source
    (Almost.both r.source computes (first_inversion r s t hi hj e))
  exact k h

end IU891

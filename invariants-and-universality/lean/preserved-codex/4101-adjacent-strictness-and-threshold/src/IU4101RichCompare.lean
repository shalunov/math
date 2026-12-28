import IU4101RichTrace
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Rich
open IU823FO IU4101ChartLift IU4101Chart IU4101LimitLocation
open IU4101InternalCollapse IU4102.Native IU4103
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4000000
variable {A : WiringData M} {a W I F U D F' U' D' i j R : M.obj}


theorem trace_step (lay : Layout A a W)
    (X : Realized A a W I F U D) (Y : Realized A a W I F' U' D')
    (sep : Separates I U U') (rev : Separates I U' U)
    (trace : TracePair A a D D' R)
    (ii : i ∈ I)
    (prev : ∀ b, b ∈ i → TagMatch A R U U' b ∧ TwinAll R b) :
    TagMatch A R U U' i := by
  obtain ⟨T,pr,eq⟩ := trace i (X.bound i ii)
  have oi := ordMember X.ordI ii
  have tag (b : M.obj) (bi : b ∈ i) :=
    (tag_past (A := A) (U := U) (U' := U') oi pr bi).mpr (prev b bi).1
  have twin (b : M.obj) (bi : b ∈ i) := (twin_past pr bi).mpr (prev b bi).2
  intro k l
  have link : Link R i k l ↔ PairRule A T i D D' k l := by
    unfold Link
    rw [eq,pair_step_read]
  refine link.trans ((rule_compare lay X Y sep rev ii tag twin k l).trans ?_)
  refine and_congr_right (fun _ => forall_congr' (fun _ => forall_congr' (fun _ => ?_)))
  unfold Parents
  exact forall_congr' (fun _ => forall_congr' (fun bi => twin_congr (link_past pr bi)))

/-- Only actual matches in the two sampled lower rosters are used.
The well-founded argument is internal to the model. -/
theorem trace_prefix (lay : Layout A a W)
    (X : Realized A a W I F U D) (Y : Realized A a W I F' U' D')
    (sep : Separates I U U') (rev : Separates I U' U)
    (trace : TracePair A a D D' R)
    {c : M.obj} (ci : c ∈ I)
    (below : ∀ i, i ∈ c → IU4101Sync.SameSamples F F' i) :
    ∀ i, i ∈ c → TagMatch A R U U' i ∧ TwinAll R i := by
  obtain ⟨Bad,bad⟩ := IU823FO.sep c ((tag_d A R U U').and (twin_d_all R)).neg
  intro b bc
  apply Classical.byContradiction
  intro fail
  obtain ⟨i,ib,minimal⟩ := lay.H.2.1 Bad (fun z => z b ((bad b).mpr ⟨bc,fail⟩))
  obtain ⟨ic,no⟩ := (bad i).mp ib
  have ii := X.ordI.1 c ci i ic
  have prev (r : M.obj) (ri : r ∈ i) : TagMatch A R U U' r ∧ TwinAll R r :=
    Classical.byContradiction (fun e => minimal r ri ((bad r).mpr
      ⟨(ordMember X.ordI ci).1 i ic r ri,e⟩))
  have tag := trace_step lay X Y sep rev trace ii prev
  exact no ⟨tag,(twin_iff_covers lay X Y ii (fun r ri => (prev r ri).2) tag).mpr
    ((samples_iff_covers lay X Y ii).mp (below i ic))⟩

theorem trace_at_cut (lay : Layout A a W)
    (X : Realized A a W I F U D) (Y : Realized A a W I F' U' D')
    (sep : Separates I F F') (rev : Separates I F' F)
    (trace : TracePair A a D D' R)
    {c : M.obj} (ci : c ∈ I)
    (below : ∀ i, i ∈ c → IU4101Sync.SameSamples F F' i) :
    TagMatch A R U U' c ∧ (TwinAll R c ↔ IU4101Sync.SameSamples F F' c) := by
  have s := separates_physical lay X Y sep
  have t := separates_physical lay Y X rev
  have prev := trace_prefix lay X Y s t trace ci below
  have tag := trace_step lay X Y s t trace ci prev
  exact ⟨tag,(twin_iff_covers lay X Y ci (fun r ri => (prev r ri).2) tag).trans
    (samples_iff_covers lay X Y ci).symm⟩

/-- Actual original chart comparison at the cut, on the two padded
raw input tables, with no enumeration of an entire ground power set. -/
theorem pair_agree_at_cut (lay : Layout A a W)
    (X : Realized A a W I F U D) (Y : Realized A a W I F' U' D')
    (sep : Separates I F F') (rev : Separates I F' F)
    {c : M.obj} (ci : c ∈ I)
    (below : ∀ i, i ∈ c → IU4101Sync.SameSamples F F' i) :
    PairAgree A a c D D' ↔ IU4101Sync.SameSamples F F' c := by
  constructor
  · rintro ⟨T,trace,twin⟩
    exact (trace_at_cut lay X Y sep rev trace ci below).2.mp twin
  · intro samples
    obtain ⟨T,trace⟩ := trace_exists lay.H A lay.ha D D'
    exact ⟨T,trace,(trace_at_cut lay X Y sep rev trace ci below).2.mpr samples⟩

end IU4101Rich

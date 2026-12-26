import IU632Compose

/-! Schröder–Bernstein for actual graphs in the membership model. -/
namespace InvariantsUniversality.Chapter6.InternalJ
open IU823FO IU16410
universe u

def Embeds (M : Model.{u}) (A B : M.obj) :=
  ∃ f, graph M.mem f (fun x => M.mem x A) (fun y => M.mem y B) ∧
    ∀ x y, M.mem x A → M.mem y A → read M f x = read M f y → x = y

def Equinumerous (M : Model.{u}) (A B : M.obj) :=
  ∃ f, graph M.mem f (fun x => M.mem x A) (fun y => M.mem y B) ∧
    ∀ y, M.mem y B → ∃! x, M.mem x A ∧ app M.mem f x y

variable {M : Model.{u}} {A B : M.obj}
set_option maxHeartbeats 800000

private theorem read_mem {f : M.obj}
    (h : graph M.mem f (fun x => M.mem x A) (fun y => M.mem y B)) :
    ∀ x, M.mem x A → M.mem (read M f x) B := by
  intro x hx
  obtain ⟨y, ⟨hy, hxy⟩, _⟩ := h.2 x hx
  rwa [read_spec h hxy]

/-- Intersect the internal closed sets containing the complement of the
range of g. Separating one more time gives the reverse inclusion. -/
private theorem fixed_set {f g : M.obj}
    (hf : ∀ x, M.mem x A → M.mem (read M f x) B)
    (hg : ∀ y, M.mem y B → M.mem (read M g y) A) :
    ∃ C, sub M.mem C A ∧ ∀ x, M.mem x A →
      (M.mem x C ↔ (¬ ∃ y, M.mem y B ∧ read M g y = x) ∨
        ∃ z, M.mem z C ∧ read M g (read M f z) = x) := by
  let seed := fun x => ¬ ∃ y, M.mem y B ∧ read M g y = x
  let step := fun x => read M g (read M f x)
  let closed := fun s =>
    (∀ x, M.mem x A → seed x → M.mem x s) ∧ (∀ x, M.mem x s → M.mem (step x) s)
  obtain ⟨C, hC⟩ := sep (M := M) A (p := fun x => ∀ s, closed s → M.mem x s)
    (by unfold closed seed step; fo)
  have inc : sub M.mem C A := fun x hx => ((hC x).mp hx).1
  have cl : closed C := by
    refine ⟨fun x hx h => (hC _).mpr ⟨hx, fun s hs => hs.1 x hx h⟩, ?_⟩
    intro x hx
    exact (hC _).mpr ⟨hg _ (hf _ (inc _ hx)), fun s hs => hs.2 x (((hC _).mp hx).2 s hs)⟩
  obtain ⟨T, hT⟩ := sep (M := M) A (p := fun x => seed x ∨ ∃ z, M.mem z C ∧ step z = x)
    (by unfold seed step; fo)
  have subT (x) (hx : M.mem x T) : M.mem x C := by
    obtain ⟨ha, h|⟨z, hz, rfl⟩⟩ := (hT _).mp hx
    · exact cl.1 x ha h
    · exact cl.2 z hz
  have ct : closed T := by
    refine ⟨fun x hx h => (hT _).mpr ⟨hx, .inl h⟩, ?_⟩
    intro x hx
    exact (hT _).mpr ⟨inc _ (cl.2 x (subT x hx)), .inr ⟨x, subT x hx, rfl⟩⟩
  exact ⟨C, inc, fun x hx => ⟨fun h => ((hT x).mp (((hC x).mp h).2 T ct)).2,
    fun h => subT x ((hT x).mpr ⟨hx, h⟩)⟩⟩

/-- The rule is f on C and the unique inverse of g elsewhere in A. -/
theorem schroeder (h : Embeds M A B) (k : Embeds M B A) : Equinumerous M A B := by
  obtain ⟨f, hf, injf⟩ := h
  obtain ⟨g, hg, injg⟩ := k
  obtain ⟨C, inc, fix⟩ := fixed_set (read_mem hf) (read_mem hg)
  let R := fun x y => M.mem y B ∧ ((M.mem x C ∧ read M f x = y) ∨
    (¬ M.mem x C) ∧ read M g y = x)
  have forward (x) (hx : M.mem x A) : ∃! y, R x y := by
    by_cases hc : M.mem x C
    · refine ⟨read M f x, ⟨read_mem hf x hx, .inl ⟨hc, rfl⟩⟩, ?_⟩
      rintro y ⟨_, ⟨_, e⟩|⟨ne, _⟩⟩
      · exact e.symm
      · exact (ne hc).elim
    · obtain ⟨y, hy, e⟩ : ∃ y, M.mem y B ∧ read M g y = x :=
        Classical.byContradiction fun hn => hc ((fix x hx).mpr (.inl hn))
      refine ⟨y, ⟨hy, .inr ⟨hc, e⟩⟩, ?_⟩
      rintro z ⟨hz, ⟨hzC, _⟩|⟨_, ez⟩⟩
      · exact (hc hzC).elim
      · exact injg _ _ hz hy (ez.trans e.symm)
  have backward (y) (hy : M.mem y B) : ∃! x, M.mem x A ∧ R x y := by
    have ha := read_mem hg y hy
    by_cases hc : M.mem (read M g y) C
    · obtain ⟨x, hx, e⟩ := ((fix _ ha).mp hc).resolve_left (fun u => u ⟨y, hy, rfl⟩)
      have ex := injg _ _ (read_mem hf _ (inc _ hx)) hy e
      refine ⟨x, ⟨inc _ hx, hy, .inl ⟨hx, ex⟩⟩, ?_⟩
      rintro z ⟨hz, _, ⟨_, ez⟩|⟨hn, rfl⟩⟩
      · exact injf _ _ hz (inc _ hx) (ez.trans ex.symm)
      · exact (hn hc).elim
    · refine ⟨read M g y, ⟨ha, hy, .inr ⟨hc, rfl⟩⟩, ?_⟩
      rintro z ⟨_, _, ⟨hz, ez⟩|⟨_, ez⟩⟩
      · exact (hc ((fix _ ha).mpr (.inr ⟨z, hz, congrArg (read M g) ez⟩))).elim
      · exact ez.symm
  let F := fun x => pick M.empty (R x)
  have d : V (base M) F := by
    apply V.pick (r := R) (V.const _)
    unfold R
    fo
  have rule (x) (hx : M.mem x A) (y) : R x y ↔ F x = y := by
    obtain ⟨z, hz, hu⟩ := forward x hx
    have e : F x = z := pick_spec hz hu
    rw [e]
    exact ⟨fun h => (hu _ h).symm, by rintro rfl; exact hz⟩
  obtain ⟨j, hj, he⟩ := graph_exists_on (M := M) A (B := fun y => M.mem y B) d
    (fun x hx => ((rule x hx _).mpr rfl).1)
  refine ⟨j, hj, fun y hy => ?_⟩
  obtain ⟨x, ⟨hx, hr⟩, hu⟩ := backward y hy
  refine ⟨x, ⟨hx, ?_⟩, ?_⟩
  · rw [← (rule x hx y).mp hr]
    exact he x hx
  · rintro z ⟨hz, hzj⟩
    exact hu z ⟨hz, (rule z hz _).mpr ((read_spec hj (he z hz)).symm.trans (read_spec hj hzj))⟩

end InvariantsUniversality.Chapter6.InternalJ

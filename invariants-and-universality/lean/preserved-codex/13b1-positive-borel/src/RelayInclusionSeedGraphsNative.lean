import RelayRelativeLocalSeedPullNative
import RelayScalarCopyMapRosterNative
import RelaySeedFactorCodeNative
import RelayInclusionTablesNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {V M : ZFCModel.{0}}

/-- Seed projections act on the old function stock. A middle witness
of an included graph composition is automatically old. -/
theorem actual_inclusion_seed_pull_iff (e : Inclusion V M) {p f g : V.obj} :
    SeedPullFunc M (e.j p) (e.j f) (e.j g) ↔ SeedPullFunc V p f g := by
  constructor
  · intro pull x y
    constructor
    · intro xy
      obtain ⟨z,xz,zy⟩ := (pull _ _).mp ((e.graph _ _ _).mpr xy)
      obtain ⟨a,b,eq,rfl,ab⟩ := actual_inclusion_graph_entry e xz
      obtain rfl := e.inj _ _ eq
      exact ⟨b,ab,(e.graph _ _ _).mp zy⟩
    · rintro ⟨z,xz,zy⟩
      exact (e.graph _ _ _).mp ((pull _ _).mpr
        ⟨_,(e.graph _ _ _).mpr xz,(e.graph _ _ _).mpr zy⟩)
  · intro pull x y
    constructor
    · intro xy
      obtain ⟨a,b,rfl,rfl,ab⟩ := actual_inclusion_graph_entry e xy
      obtain ⟨d,ad,db⟩ := (pull _ _).mp ab
      exact ⟨_,(e.graph _ _ _).mpr ad,(e.graph _ _ _).mpr db⟩
    · rintro ⟨z,xz,zy⟩
      obtain ⟨a,b,rfl,rfl,ab⟩ := actual_inclusion_graph_entry e xz
      obtain ⟨c,d,eq,rfl,cd⟩ := actual_inclusion_graph_entry e zy
      obtain rfl := e.inj _ _ eq
      exact (e.graph _ _ _).mpr ((pull _ _).mpr ⟨_,ab,cd⟩)

theorem actual_inclusion_seed_factor_code (e : Inclusion V M) {p q q' k : V.obj}
    (code : SeedFactorCode V p q q' k) :
    SeedFactorCode M (e.j p) (e.j q) (e.j q') (e.j k) := by
  intro x y
  constructor
  · intro xy
    obtain ⟨a,b,rfl,rfl,ab⟩ := actual_inclusion_graph_entry e xy
    obtain ⟨f,g,fa,gb,pull⟩ := (code _ _).mp ab
    exact ⟨_,_,(e.graph _ _ _).mpr fa,(e.graph _ _ _).mpr gb,
      (actual_inclusion_seed_pull_iff e).mpr pull⟩
  · rintro ⟨f,g,fx,gy,pull⟩
    obtain ⟨a,b,rfl,rfl,ab⟩ := actual_inclusion_graph_entry e fx
    obtain ⟨c,d,rfl,rfl,cd⟩ := actual_inclusion_graph_entry e gy
    exact (e.graph _ _ _).mpr ((code _ _).mpr
      ⟨_,_,ab,cd,(actual_inclusion_seed_pull_iff e).mp pull⟩)

theorem actual_inclusion_scalar_copy_code (e : Inclusion V M) {q q' p k : V.obj}
    (code : ScalarCopyGraphCode V q q' p k) :
    ScalarCopyGraphCode M (e.j q) (e.j q') (e.j p) (e.j k) := by
  intro x y
  constructor
  · intro xy
    obtain ⟨a,b,rfl,rfl,ab⟩ := actual_inclusion_graph_entry e xy
    obtain ⟨f,g,fa,fg,gb⟩ := (code _ _).mp ab
    exact ⟨_,_,(e.graph _ _ _).mpr fa,(e.graph _ _ _).mpr fg,(e.graph _ _ _).mpr gb⟩
  · rintro ⟨f,g,fx,fg,gy⟩
    obtain ⟨a,b,rfl,rfl,ab⟩ := actual_inclusion_graph_entry e fx
    obtain ⟨c,d,rfl,rfl,cd⟩ := actual_inclusion_graph_entry e gy
    exact (e.graph _ _ _).mpr ((code _ _).mpr ⟨_,_,ab,(e.graph _ _ _).mp fg,cd⟩)

/-- All requirements here concern the predecessor's own seed stock. In
particular the conclusion does not identify it with an ambient map space. -/
theorem actual_included_seed_transition (e : Inclusion V M) {D D' A F F' H K T U q q' p a : V.obj}
    (lo : ExactSeedQuotient V D F A H T q) (hi : ExactSeedQuotient V D' F' A K U q')
    (pm : V.Map p D' D) (am : V.Map a T U) (code : SeedFactorCode V p q q' a) :
    M.Map (e.j q) (e.j H) (e.j T) ∧ M.Onto (e.j q) (e.j H) (e.j T) ∧
    M.Map (e.j q') (e.j K) (e.j U) ∧ M.Map (e.j a) (e.j T) (e.j U) ∧
    SeedFactorCode M (e.j p) (e.j q) (e.j q') (e.j a) ∧
    ∀ f, M.mem f (e.j H) → ∃ g, M.mem g (e.j K) ∧ SeedPullFunc M (e.j p) f g := by
  refine ⟨lift_map e lo.map,?_,lift_map e hi.map,lift_map e am,
    actual_inclusion_seed_factor_code e code,actual_relative_local_seed_pull e lo hi pm⟩
  intro x xt
  obtain ⟨y,yt,rfl⟩ := (e.members _ _).mp xt
  obtain ⟨f,fh,fy⟩ := lo.onto _ yt
  exact ⟨_,(e.mem _ _).mpr fh,(lift_app e lo.map fh).trans (congrArg e.j fy)⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets

import IU13BLPullRank
import IU13BDyLocus

/-! The same restricted graph traces are available in the Cantor and
interval cases. No replacement of continuity by a Borel recoding. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel Line.Lz Line.Intervals Line.Dyad
universe u
variable {M : ZFCModel.{u}} {L : Line M}
  {I J F f g A D A' D' P Q r t B T C W d H Y N E : M.obj}

def Traces (M : ZFCModel.{u}) (T C D : M.obj) :=
  ∀ K h, Closed M (M.power M.omega) T K → Continuous M (M.power M.omega) T h →
    (∀ x, M.mem x K → Eventually M M.omega x → M.app h x = M.empty) →
    ∃ V, M.mem V C ∧ ∀ x, M.mem x V ↔ M.mem x K ∧ M.atPair D x (M.app h x)

theorem cantor_traces (c : Generated M (M.power M.omega) T C)
    (t : Tests M (M.power M.omega) T C D) : Traces M T C D := by
  intro K h k m _
  obtain ⟨U,v,q⟩ := t h m
  obtain ⟨W,w,p⟩ := inter_borel c.sigma (closed_borel c k) v
  refine ⟨W,w,fun x => (p _).trans (and_congr_right ?_)⟩
  intro hx
  exact (q _).trans (and_iff_right (k.1 _ hx))

theorem interval_traces (ct : ∀ U, M.mem U T ↔ CantorOpen M U)
    (c : Generated M (M.power M.omega) T C)
    (e : Expansion L I J F f) (top : ∀ U, M.mem U t ↔ L.Open U)
    (sp : Subspace M I t r) (b : Generated M I r B)
    (s : SquareInverse M (M.power M.omega) f A D)
    (sec : Sections M I B A) (test : Tests M I r B A) :
    Sections M (M.power M.omega) C D ∧ Traces M T C D := by
  constructor
  · intro x hx
    obtain ⟨V,m,k⟩ := sec _ (e.map.2 _ hx).1
    obtain ⟨U,p,q⟩ := pull c b (Line.Dyad.continuous e top sp ct) m
    refine ⟨U,p,fun y => (q _).trans (and_congr_right ?_)⟩
    intro hy
    exact (k _).trans ((and_iff_right (e.map.2 _ hy).1).trans (s _ _ hx hy).symm)
  · intro K h k m zero
    obtain ⟨W,w,p⟩ := graph_trace e top sp b ct c k m zero test
    refine ⟨W,w,fun x => (p _).trans (and_congr_right ?_)⟩
    intro hx
    exact (s _ _ (k.1 _ hx) (m.1.2 _ (k.1 _ hx)).1).symm

end IU13B.ModelBT.Wadge.Rank

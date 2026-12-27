import FamilyImages1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q Z A T C B : M.obj}

theorem metric_list (cl : GroupCode M → Prop)
    (cp : M.CountablePower M.K) (q : Fractions M Q) (size : M.AtMost Z (M.power M.K))
    (r : Roster M M.K Q Z T) (c : Together M M.K Q Z T C)
    (a : AbelianRoster M Z B) (sub : M.sub A Z)
    (test : ∀ (H : GroupCode M) d, M.mem (diagram H d) Z →
      (M.mem (diagram H d) A ↔ cl H))
    (stable : ∀ (G H : GroupCode M) i, Copy G H i → cl G → cl H) :
    GroupUpper M (MetricClass M cl) := by
  have read (z) (hz : M.mem z A) := (r.2 z _).mpr ⟨sub _ hz,rfl⟩
  obtain ⟨D,b,k⟩ := count_image A (M.env T) (fun s => Retop M (s 2) (s 1) (s 0))
    (by unfold Retop Components; sets16410) (by unfold Retop Components; sets16410) (by
      intro z hz
      obtain ⟨H,d,rfl,_⟩ := read _ hz
      exact ⟨_,(retop H r.1 (sub _ hz)).mpr rfl,fun _ h => (retop H r.1 (sub _ hz)).mp h⟩)
  refine ⟨D,ZFCModel.trans b (ZFCModel.trans (sub_bound sub) size),?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,u⟩ := (k _).mp hy
    obtain ⟨H,d,rfl,j⟩ := read _ hz
    exact ⟨H,_,(retop H r.1 (sub _ hz)).mp u,j.metric,j.weight,(test H d (sub _ hz)).mp hz⟩
  intro G s h
  obtain ⟨H,t,i,d,_,l,v,w,m,_⟩ := realize G cp q r c a h.1 h.2.1
  exact ⟨H,t,i,(k _).mpr ⟨_,(test H d w).mpr (stable G H i l h.2.2),
    (retop H r.1 w).mpr (congrArg (diagram H) m.symm)⟩,v⟩

def MetricLists (M : ZFCModel.{0}) :=
  GroupUpper M (MetricClass M (fun _ => True)) ∧
  GroupUpper M (MetricClass M Abelian) ∧
  ∀ W, WordSystem M W → GroupUpper M (MetricClass M (fun H => Satisfies H W))

theorem metric_lists (cp : M.CountablePower M.K) : MetricLists M := by
  obtain ⟨Q,q,h⟩ := fractions M
  obtain ⟨Z,T,s,r⟩ := metric_roster q h
  obtain ⟨C,c⟩ := Ground.simultaneous q r
  obtain ⟨B,b⟩ := abelian_roster M Z
  refine ⟨metric_list _ cp q s r c b (A := Z) (fun _ j => j)
    (fun _ _ j => iff_of_true j trivial) (fun _ _ _ _ => id),
    metric_list _ cp q s r c b b.1
      (fun H d j => (b.2 H d).trans (and_iff_right j))
      (fun G _ _ l => (copy_abelian G l).mp),?_⟩
  intro W _
  obtain ⟨V,v⟩ := law_roster M Z W
  exact metric_list _ cp q s r c b v.1
    (fun H d j => (v.2 H d).trans (and_iff_right j))
    (fun G _ _ l => (copy_words G l).mp)

end IU1796.History

import CountableGrid1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G H J : GroupCode M) {s t v R i z T d f b : M.obj}

def WrittenGood (M : ZFCModel.{0}) (A m e B n u s t R i f : M.obj) :=
  (IU16411.Graph M f A B ∧ M.atPair f e u ∧ Respects M A m n f) ∧
  Pulls M A s t f ∧ Shrinks M A e u s t R i f

theorem dWritten (M : ZFCModel.{0}) (A m e B n u s t R i f : Nat) :
    M.D (fun v => WrittenGood M (v A) (v m) (v e) (v B) (v n) (v u) (v s) (v t) (v R) (v i) (v f)) := by
  unfold WrittenGood IU16411.Graph Respects IU16411.Mult Pulls Shrinks Visits
  sets16410

theorem written (hs : GroupTopology G s) :
    WrittenGood M G.carrier G.mul G.id H.carrier H.mul H.id s t R i f ↔
      IU16411.Good G H s t R i f := by
  unfold WrittenGood
  rw [← IU16411.hom_iff]
  constructor
  · rintro ⟨hm,hc,hr⟩
    refine ⟨hm, ?_, ?_⟩
    · intro V hv x hx h
      obtain ⟨U,hu,hxU,k⟩ := hc V hv x hx ((visits hm.1 hx).mpr h)
      exact ⟨U,hu,hxU,fun y hy => (visits hm.1 (hs.subsets U hu y hy)).mp (k y hy)⟩
    · intro U hu hx he
      obtain ⟨V,hv,hi,k⟩ := hr U hu hx he
      exact ⟨V,hv,hi,fun y hy h => k y hy ((visits hm.1 hy).mpr h)⟩
  · rintro ⟨hm,hc,hr⟩
    refine ⟨hm, ?_, ?_⟩
    · intro V hv x hx h
      obtain ⟨U,hu,hxU,k⟩ := hc V hv x hx ((visits hm.1 hx).mp h)
      exact ⟨U,hu,hxU,fun y hy => (visits hm.1 (hs.subsets U hu y hy)).mpr (k y hy)⟩
    · intro U hu hx he
      obtain ⟨V,hv,hi,k⟩ := hr U hu hx he
      exact ⟨V,hv,hi,fun y hy h => k y hy ((visits hm.1 hy).mp h)⟩

def FactorChoice (M : ZFCModel.{0}) (A m e s R T i z : M.obj) :=
  ∃ B n u j d t f, Components M z B n u j d ∧ M.atPair T z t ∧ WrittenGood M A m e B n u s t R i f

theorem dChoice (M : ZFCModel.{0}) (A m e s R T i z : Nat) :
    M.D (fun v => FactorChoice M (v A) (v m) (v e) (v s) (v R) (v T) (v i) (v z)) := by
  unfold FactorChoice Components
  repeat first | apply dWritten | apply D.some | apply D.both | apply D.orderedEq | apply D.atPair

theorem choose_factor {Z Y : M.obj} (hs : GroupTopology G s) (tm : M.Map T Z Y)
    (hz : M.mem (diagram H d) Z) :
    FactorChoice M G.carrier G.mul G.id s R T i (diagram H d) ↔
      ∃ f, IU16411.Good G H s (M.app T (diagram H d)) R i f := by
  constructor
  · rintro ⟨B,n,u,j,e,t,a,v,c,w⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tuple_inj (components_iff.mp v)
    rw [map_at tm c]
    exact ⟨a,(written G H hs).mp w⟩
  rintro ⟨a,w⟩
  exact ⟨_,_,_,_,_,_,a,components_iff.mpr rfl,(tm.2 _ hz).2,(written G H hs).mpr w⟩

end IU1796.History

import LinearLists1796
import AbelianLists1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground
variable {M : ZFCModel.{0}} {Z : M.obj}

def HostFamily (M : ZFCModel.{0}) (Z : M.obj) :=
  ∀ z, M.mem z Z → ∃ H : GroupCode M, ∃ t,
    z = diagram H t ∧ WeightLE H t M.K ∧ (Metrizable H t ∨ HausdorffSIN H t)

def ReceivesOne (Z : M.obj) (G : GroupCode M) (s : M.obj) :=
  ∃ H : GroupCode M, ∃ t f, M.mem (diagram H t) Z ∧ TopEmbedding G H s t f

/-- These inclusions act on the whole actual set of hosts at once. -/
theorem metric_hosts {cl : GroupCode M → Prop} (l : GroupList M Z (MetricClass M cl)) :
    HostFamily M Z ∧
      ∀ (G : GroupCode M) s, Metrizable G s → WeightLE G s M.K → cl G → ReceivesOne Z G s := by
  refine ⟨?_,fun G s h w c => l.2 G s ⟨h,w,c⟩⟩
  intro z hz
  obtain ⟨H,t,rfl,g,w,_⟩ := l.1 _ hz
  exact ⟨H,t,rfl,w,.inl g⟩

theorem abelian_hosts (l : GroupList M Z (AllAbelian M)) :
    HostFamily M Z ∧ ∀ (G : GroupCode M) s, Metrizable G s →
      WeightLE G s M.K → Abelian G → ReceivesOne Z G s := by
  refine ⟨?_,fun G s h w ab => l.2 G s ⟨⟨h.toGroupTopology,h.hausdorff⟩,ab,w⟩⟩
  intro z hz
  obtain ⟨H,t,rfl,g,a,w⟩ := l.1 _ hz
  exact ⟨H,t,rfl,w,.inr (g.sin H a)⟩

def LinearReduction (s : ScalarSystem M) (S A f m P a : M.obj) :=
  ∀ Y, LinearList s S A f m P a Y →
    ∃ Z, M.AtMost Z Y ∧ HostFamily M Z ∧
      ∀ (G : GroupCode M) σ d, EligibleReal s S A f m P a G σ d →
        ∃ t, NormTopology G d t ∧ MetricClass M Abelian G t ∧ ReceivesOne Z G t

theorem linear_reduction (cp : M.CountablePower M.K) (s : ScalarSystem M)
    (S A f m P a : M.obj) : LinearReduction s S A f m P a := by
  intro Y l
  obtain ⟨Z,b,r,c⟩ := additive_hosts cp l
  refine ⟨Z,b,?_,?_⟩
  · intro z h
    obtain ⟨H,t,rfl,g,w,_⟩ := r _ h
    exact ⟨H,t,rfl,w,.inl g⟩
  intro G σ d n
  obtain ⟨t,_,k,w⟩ := norm_additive G cp n
  exact ⟨t,k.opens G,w,c G σ d n t (k.opens G)⟩

end IU1796.History

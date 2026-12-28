import IU13BNativeMSCompleteTowerTest
import IU13BNativeMSOrdinalFactorRecord
import IU13BNativeMSStageCode

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Large
variable {M : ZFCModel.{0}}

def NativeTowerRepresentative (M : ZFCModel.{0}) (F L V i f : M.obj) :=
  ∃ B l v, M.atPair F i B ∧ M.atPair L i l ∧ M.atPair V i v ∧ M.mem f B ∧ M.atPair l f v

/-- Obtain a single original internal sequence of representatives
from an actual sequence of tower ordinal quotient values. Onto is used
in the original model, and Choice is used on an actual coded relation. -/
theorem native_ordinal_tower_representatives {α Y N F FF T L FL V FV : M.obj}
    (fm : M.Map F M.omega FF) (lm : M.Map L M.omega FL) (vm : M.Map V M.omega FV)
    (p : ∀ i, M.mem i M.omega →
      OrdPowerPresentation M (M.app Y i) (M.app N i) α (M.app F i) (M.app T i) (M.app L i))
    (v : ∀ i, M.mem i M.omega → M.mem (M.app V i) (M.app T i)) :
    ∃ H, M.Map H M.omega (M.sUnion FF) ∧
      ∀ i, M.mem i M.omega →
        M.mem (M.app H i) (M.app F i) ∧ M.app (M.app L i) (M.app H i) = M.app V i := by
  obtain ⟨R,r⟩ := M.relate M.omega (M.sUnion FF) (push F (push L (M.env V)))
    (fun s => NativeTowerRepresentative M (s 2) (s 3) (s 4) (s 0) (s 1))
    (by unfold NativeTowerRepresentative; sets16410)
  change M.Rel M.omega (M.sUnion FF) R (NativeTowerRepresentative M F L V) at r
  obtain ⟨H,hm,read⟩ := select r (by
    intro i iw
    obtain ⟨f,ff,e⟩ := (p _ iw).onto _ (v _ iw)
    exact ⟨f,(M.laws.union_spec _ _).mpr ⟨_,(fm.2 _ iw).1,ff⟩,
      _,_,_,(fm.2 _ iw).2,(lm.2 _ iw).2,(vm.2 _ iw).2,ff,e ▸ ((p _ iw).rank.2 _ ff).2⟩)
  refine ⟨H,hm,fun i iw => ?_⟩
  obtain ⟨B,l,a,fb,ll,va,hb,lr⟩ := read _ iw
  rw [←map_at lm ll,←map_at vm va] at lr
  exact ⟨(map_at fm fb).symm ▸ hb,map_at (p _ iw).rank lr⟩

/-- The reverse ordinal flip: a countably complete exact tower admits
no internally coded sequence strictly descending through its actual
ordinal factor maps. One shared assignment satisfies all the positive
tests, so the selected representatives would descend on genuine ω. -/
theorem native_complete_tower_no_factor_descent
    {κ Q J Lg S O X PLabel Y FY N F FF T L FL P FP E V FV α : M.obj}
    (ym : M.Map Y M.omega FY) (pm : M.Map P M.omega FP)
    (fm : M.Map F M.omega FF) (lm : M.Map L M.omega FL) (vm : M.Map V M.omega FV)
    (sorted : ∀ i, M.mem i M.omega →
      SortedLabelStage M κ J (M.app Lg i) (M.app S i) (M.app O i)
        (M.app X i) (M.app Y i) (M.app PLabel i) (M.app N i))
    (p : ∀ i, M.mem i M.omega →
      OrdPowerPresentation M (M.app Y i) (M.app N i) α (M.app F i) (M.app T i) (M.app L i))
    (projection : StageProjection M Y P)
    (restrict : ∀ i b, M.mem i M.omega → M.mem b (M.app Y (M.succ i)) →
      M.sub (M.app (M.app P i) b) b)
    (factors : ∀ i, M.mem i M.omega →
      NativeOrdinalFactorRecord M (M.app Y (M.succ i)) (M.app T i)
        (M.app T (M.succ i)) (M.app L i) (M.app L (M.succ i)) (M.app P i) (M.app E i))
    (fil : ∀ i, M.mem i M.omega → PowerFilter M (M.app Y i) (M.app N i))
    (sc : ∀ i D, M.mem i M.omega → M.mem D (M.app N i) → M.sub D (M.app Y i))
    (complete : CountableLabelComplete M κ Q Y N)
    (v : ∀ i, M.mem i M.omega → M.mem (M.app V i) (M.app T i))
    (desc : ∀ i, M.mem i M.omega →
      M.mem (M.app V (M.succ i)) (M.app (M.app E i) (M.app V i))) : False := by
  obtain ⟨H,hm,rep⟩ := native_ordinal_tower_representatives fm lm vm p v
  have funs : StageFunctions M α Y H := fun i iw => ((p _ iw).maps _).mp (rep _ iw).1
  refine native_complete_tower_no_large_descent ym pm hm projection funs fil sc restrict ?_ complete ?_
  · intro i a b iw ay by'
    exact ⟨_,((sorted _ iw).labels _).mp ay,((sorted _ iw).labels _).mp by'⟩
  · intro i iw
    have iw' := M.laws.infinity.1.2 _ iw
    have fi := (rep _ iw).1
    have fj := (rep _ iw').1
    have lower := p _ iw
    have upper := p _ iw'
    have proj := projection _ iw
    have fx := funs _ iw
    obtain ⟨B,bm,read⟩ := internal_map_compose proj fx
    have bF := (upper.maps _).mpr bm
    have pull := (def_pull_function_iff proj fx bm).mpr read
    have e := (factors _ iw).2.1 _ _ _ _ (lower.rank.2 _ fi).2 (upper.rank.2 _ bF).2 pull
    have fe := map_at (factors _ iw).1 e
    rw [(rep _ iw).2] at fe
    have d := desc _ iw
    rw [fe,←(rep _ iw').2] at d
    obtain ⟨U,u,lt⟩ := (upper.less _ _ fj bF).mp d
    exact ⟨U,u,fun b bu => by
      have w := lt _ bu
      change M.mem (M.app (M.app H (M.succ i)) b) (M.app B b) at w
      rw [read _ (sc _ _ iw' u _ bu)] at w
      exact w⟩

end IU13B1.Large

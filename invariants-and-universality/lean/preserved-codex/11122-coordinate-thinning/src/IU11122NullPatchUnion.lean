import IU11122PatchRoster

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {X b μ S c η Z h f F A B T N' D E R H K u v w x y z g n : V.obj}

/-- Disjointify one successor by removing the old prefix. The new
part is a measurable subset of the next null patch. -/
theorem null_patch_step (pr : Probability V.toSets X b μ)
    (ma : V.mem A b) (md : V.mem D b) (mt : V.mem T b)
    (un : UnionOf V.toSets A D T) (za : V.app μ A = V.empty)
    (zd : V.app μ D = V.empty) : V.app μ T = V.empty := by
  apply split_null V.laws pr mt ma za
  intro W mw dif
  have le : V.sub W D := by
    intro x mx
    obtain ⟨inT,out⟩ := (dif x).mp mx
    exact ((un x).mp inT).resolve_left out
  have bound := measure_mono pr mw md le
  rw [zd] at bound
  exact empty_bound bound

/-- The induction predicate reads both internal graphs at each step.
All indices, including those beyond the external numerals, are covered. -/
theorem null_patch_prefixes (pr : Probability V.toSets X b μ) (md : V.Map D V.omega b)
    (zero : ∀ n, V.mem n V.omega → V.app μ (V.app D n) = V.empty)
    (pref : Prefixes V b D g) :
    ∀ n, V.mem n V.omega → V.app μ (V.app g n) = V.empty := by
  obtain ⟨_,mμ⟩ := pr.2.1
  have check (n) (mn : V.mem n V.omega) :
      (∃ a, V.atPair g n a ∧ V.atPair μ a V.empty) ↔ V.app μ (V.app g n) = V.empty := by
    constructor
    · rintro ⟨a,na,ae⟩
      rw [map_at pref.1 na,map_at mμ ae]
    intro eq
    have row := pref.1.2 n mn
    have entry := (mμ.2 _ row.1).2
    rw [eq] at entry
    exact ⟨_,row.2,entry⟩
  have ind := V.induct (push g (push μ (V.env V.empty)))
    (fun s => ∃ a, V.atPair (s 1) (s 0) a ∧ V.atPair (s 2) a (s 3)) (by int16410)
  have rows : ∀ n, V.mem n V.omega → ∃ a, V.atPair g n a ∧ V.atPair μ a V.empty := by
    apply ind
    · apply (check _ V.laws.infinity.1.1).mpr
      rw [pref.2.1,pr.2.2.2.1]
    intro n mn ih
    have sn := V.laws.infinity.1.2 _ mn
    apply (check _ sn).mpr
    exact null_patch_step pr (pref.1.2 _ mn).1 (md.2 _ mn).1 (pref.1.2 _ sn).1
      (pref.2.2 n mn) ((check n mn).mp ih) (zero n mn)
  exact fun n mn => (check n mn).mp (rows n mn)

/-- Continuity of the source probability on the increasing prefix graph
gives zero mass for the actual measurable union of arbitrary null patches. -/
theorem null_patch_union (pr : Probability V.toSets X b μ) (md : V.Map D V.omega b)
    (zero : ∀ n, V.mem n V.omega → V.app μ (V.app D n) = V.empty) :
    ∃ H, V.mem H b ∧ UnionSeq V.toSets D H ∧ V.app μ H = V.empty := by
  obtain ⟨H,mH,un⟩ := union_event pr.1 md
  obtain ⟨g,pref,_⟩ := measurable_prefixes pr.1 md
  have alln := null_patch_prefixes pr md zero pref
  refine ⟨H,mH,un,?_⟩
  apply empty_bound (V := V)
  intro q mq
  have cont := pr.2.2.2.2.2.2 g H pref.1 pref.increasing (pref.union md un) q
  obtain ⟨n,mn,mem⟩ := cont.mp mq
  rw [alln n mn] at mem
  exact mem

end
end IU11122

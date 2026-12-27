import IU11122BranchMass

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ : V.obj} {A₀ B₀ C₀ D₀ M₀ N₀ : N V}

/-- Continuity for the decreasing branch, in complement form. The map
P runs over every internal finite level, with union X minus {u}. -/
def BranchLimit (V : ZFCModel.{0}) (x b μ u P t : V.obj) :=
  V.Map P V.omega b ∧ Inc V.toSets P ∧
  (∀ n, V.mem n V.omega → ∀ v, V.mem v (V.app P n) ↔ V.mem v x ∧ ¬ Match2 V v u n) ∧
  V.mem t b ∧ Diff V.toSets x (V.singleton u) t ∧ UnionSeq V.toSets P t ∧
  ∀ q, V.mem q (V.app μ t) ↔ ∃ n, V.mem n V.omega ∧ V.mem q (V.app μ (V.app P n))

variable (fair : FairProduct V.toSets V.one j x b μ)
include fair

theorem branch_continuity (mu : V.mem u x) : ∃ P t, BranchLimit V x b μ u P t := by
  have pr := fair.2.2.2.1
  obtain ⟨R,hR⟩ := V.relate V.omega b (push x (V.env u)) (fun z =>
    ∀ v, V.mem v (z 1) ↔ V.mem v (z 2) ∧ ¬ Match2 V v (z 3) (z 0))
    (by repeat' first | apply dMatch2 | apply D.atom | apply D.both | apply D.neg | apply D.iff | apply D.every)
  obtain ⟨P,mp,sel⟩ := select hR (by
    intro n mn
    obtain ⟨e,me,be⟩ := branch_event fair mu mn
    obtain ⟨a,ha⟩ := difference V.laws x e
    refine ⟨a,pr.1.2.2.1 _ _ _ pr.1.2.1 me ha,fun v => ?_⟩
    change V.mem v a ↔ V.mem v x ∧ ¬ Match2 V v u n
    rw [ha v,be v]; tauto)
  have key : ∀ n, V.mem n V.omega → ∀ v, V.mem v (V.app P n) ↔ V.mem v x ∧ ¬ Match2 V v u n := sel
  have inc : Inc V.toSets P := by
    intro n mn v mv
    obtain ⟨m,no⟩ := (key _ mn v).mp mv
    exact (key _ (V.laws.infinity.1.2 _ mn) v).mpr
      ⟨m,fun h => no ((match_next _ _ _ _).mp h).1⟩
  obtain ⟨t,mt,un⟩ := union_event pr.1 mp
  refine ⟨P,t,mp,inc,key,mt,?_,un,pr.2.2.2.2.2.2 _ _ mp inc un⟩
  intro v
  rw [un v,singleton_iff V.laws]
  constructor
  · rintro ⟨n,mn,m⟩
    obtain ⟨mv,no⟩ := (key _ mn _).mp m
    exact ⟨mv,fun e => no (by rw [e];exact fun _ _ => Iff.rfl)⟩
  rintro ⟨mv,ne⟩
  by_contra h
  apply ne (all_bits fair mv mu ?_)
  intro i mi
  have ms := V.laws.infinity.1.2 _ mi
  exact Classical.byContradiction fun bad => h ⟨_,ms,(key _ ms _).mpr
    ⟨mv,fun agree => bad (agree i ((V.mem_succ _ _).mpr (.inr rfl)))⟩⟩

theorem branch_null (hd : Dyadic V d) (mu : V.mem u x) :
    V.mem (V.singleton u) b ∧ V.app μ (V.singleton u) = V.empty ∧
    ∃ P t, BranchLimit V x b μ u P t := by
  have pr := fair.2.2.2.1
  obtain ⟨P,t,lim⟩ := branch_continuity fair mu
  have diff : Diff V.toSets x t (V.singleton u) := by
    intro v
    rw [lim.2.2.2.2.1 v,singleton_iff V.laws]
    exact ⟨fun eq => ⟨eq.symm ▸ mu,fun h => h.2 eq⟩,
      fun h => Classical.byContradiction fun ne => h.2 ⟨h.1,ne⟩⟩
  have meas := pr.1.2.2.1 _ _ _ pr.1.2.1 lim.2.2.2.1 diff
  refine ⟨meas,empty_bound (V := V) ?_,P,t,lim⟩
  intro q m
  obtain ⟨a,n,pa,pn,rfl⟩ := read_pos ((pr.2.2.1 _ meas).2.1 _ m).1
  obtain ⟨e,me,be⟩ := branch_event fair mu n.num
  have sub : V.sub (V.singleton u) e := by
    intro v mv
    obtain rfl := (singleton_iff V.laws _ _).mp mv
    exact (be _).mpr ⟨mu,fun _ _ => Iff.rfl⟩
  have l := ((branch_weight fair hd mu n me be _).mp (measure_mono pr meas me sub _ m)).2
  have bad := (frac_lt (A := a) (C := 1) pn (hd.pos n)).mp l
  have le : hd.width n ≤ a*hd.width n := by
    simpa using mul_le_mul_of_nonneg_right (ge_one pa) (hd.pos n).le
  rw [one_mul] at bad
  exact ((hd.growth n).not_ge (le.trans bad.le)).elim

end
end IU11122

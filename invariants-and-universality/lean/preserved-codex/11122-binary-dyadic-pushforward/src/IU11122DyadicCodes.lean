import IU11122UpperTail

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

def PrefixValue (V : ZFCModel.{0}) (u : V.obj) (n a : N V) :=
  ∃ f, ∃ hf : BinaryRun V u f, digitNum hf n = a

def TailCode (V : ZFCModel.{0}) (x : V.obj) (n a : N V) (bit : Bool) (u : V.obj) :=
  V.mem u x ∧ PrefixValue V u n a ∧ Tail V u n.val bit

theorem prefix_value_iff (hf : BinaryRun V u f) (n a : N V) :
    PrefixValue V u n a ↔ digitNum hf n = a := by
  refine ⟨?_,fun h => ⟨f,hf,h⟩⟩
  rintro ⟨g,hg,h⟩
  exact ((prefix_iff hf hg n).mp (fun _ _ => Iff.rfl)).trans h

theorem canonical_class (ev : BinaryEval V x d S F) (mu : V.mem u x) (n k : N V) :
    Principal V (plusQ k (ev.dy.width n)) (V.app F u) ↔
      TailCode V x n k false u ∨ ∃ a, k = a+1 ∧ TailCode V x n a true u := by
  obtain ⟨f,hf,lim⟩ := ev.reads _ mu
  let a := digitNum hf n
  have p := ev.dy.pos n
  constructor
  · intro h
    have le : a ≤ k := le_of_not_gt fun l => by
      have m := (prefix_ray ev.dy hf lim n k).mpr (.inl l)
      exact ((lessQ_pp p p).mp ((h _).mp m)).false
    have up : k ≤ a+1 := le_of_not_gt fun l => by
      have m := (h _).mpr ((lessQ_pp p p).mpr (times_lt l p))
      exact ((lessQ_pp p p).mp (binary_upper ev.dy hf lim m n)).false
    rcases le.eq_or_lt with e|l
    · subst k
      exact .inl ⟨mu,⟨f,hf,rfl⟩,(low_canonical ev.dy hf lim n).mp h⟩
    have e := le_antisymm up (step_le.mpr l)
    subst k
    exact .inr ⟨a,rfl,mu,⟨f,hf,rfl⟩,(high_canonical ev.dy hf lim n).mp h⟩
  rintro (⟨_,ha,t⟩|⟨b,rfl,_,hb,t⟩)
  · rw [← (prefix_value_iff hf _ _).mp ha]
    exact low_tail ev.dy hf lim n t
  rw [← (prefix_value_iff hf _ _).mp hb]
  exact high_tail ev.dy hf lim n t

theorem extreme_iff (ev : BinaryEval V x d S F) (mu : V.mem u x) :
    (ZeroCut V (V.app F u) ↔ Tail V u V.empty false) ∧
    (Principal V (plusQ 1 1) (V.app F u) ↔ Tail V u V.empty true) := by
  obtain ⟨f,hf,lim⟩ := ev.reads _ mu
  have low := low_canonical ev.dy hf lim 0
  have high := high_canonical ev.dy hf lim 0
  rw [digit_start,ev.dy.start] at low
  rw [digit_start,ev.dy.start,zero_add] at high
  refine ⟨⟨fun h => low.mp ?_,fun t => principal_zero (low.mpr t)⟩,high⟩
  intro q
  exact (h q).trans (lessQ_iff.trans (and_congr Iff.rfl (and_iff_right (sign_plus _ N.one_pos)))).symm

variable (fair : FairProduct V.toSets V.one j x b μ)
include fair

theorem tail_unique {n a : N V} {bit : Bool} (cu : TailCode V x n a bit u)
    (cv : TailCode V x n a bit v) : u = v := by
  obtain ⟨mu,⟨_,hf,eq⟩,tu⟩ := cu
  obtain ⟨mv,⟨_,hg,eq'⟩,tv⟩ := cv
  apply all_bits fair mu mv
  intro i mi
  by_cases l : V.mem i n.val
  · exact (prefix_iff hf hg n).mpr (eq.trans eq'.symm) _ l
  exact (tu _ mi l).trans (tv _ mi l).symm

theorem tail_exists (hd : Dyadic V d) (n a : N V) (l : a < hd.width n) (bit : Bool) :
    ∃ u, TailCode V x n a bit u ∧ V.mem (V.singleton u) b ∧
      V.app μ (V.singleton u) = V.empty ∧ ∃ P t, BranchLimit V x b μ u P t := by
  obtain ⟨v,_,mv,hf,eq⟩ := binary_every fair hd n a l
  obtain ⟨u,mu,k,h⟩ := splice fair mv n.val bit
  obtain ⟨f,hg⟩ := binary_run V u
  exact ⟨u,⟨mu,⟨f,hg,((prefix_iff hg hf n).mp k).trans eq⟩,h⟩,branch_null fair hd mu⟩

end
end IU11122

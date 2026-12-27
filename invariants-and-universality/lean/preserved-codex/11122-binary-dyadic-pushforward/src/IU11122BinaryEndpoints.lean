import IU11122DyadicCodes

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

def NullPath (V : ZFCModel.{0}) (x b μ u : V.obj) :=
  V.mem u x ∧ V.mem (V.singleton u) b ∧ V.app μ (V.singleton u) = V.empty ∧
    ∃ P t, BranchLimit V x b μ u P t

def Extremes (V : ZFCModel.{0}) (x b μ F : V.obj) :=
  ∃ u v, u ≠ v ∧ NullPath V x b μ u ∧ NullPath V x b μ v ∧
    Tail V u V.empty false ∧ Tail V v V.empty true ∧
    ∀ t, V.mem t x →
      (ZeroCut V (V.app F t) ↔ t = u) ∧
      (Principal V (plusQ 1 1) (V.app F t) ↔ t = v)

def SharedBoundary (V : ZFCModel.{0}) (x b μ F : V.obj) (n a D : N V) :=
  ∃ u v, u ≠ v ∧ NullPath V x b μ u ∧ NullPath V x b μ v ∧
    TailCode V x n a true u ∧ TailCode V x n (a+1) false v ∧
    V.app F u = V.app F v ∧
    ∀ t, V.mem t x → (Principal V (plusQ (a+1) D) (V.app F t) ↔ t = u ∨ t = v)

theorem different_tails {n : N V} (tu : Tail V u n.val false) (tv : Tail V v n.val true) :
    u ≠ v := by
  rintro rfl
  exact Bool.false_ne_true ((tu _ n.num (not_self V _)).mp ((tv _ n.num (not_self V _)).mpr rfl))

theorem next_injective {a b : N V} (h : a+1 = b+1) : a = b := by
  rw [add_comm a,add_comm b] at h
  exact le_antisymm (le_of_not_gt fun l => (plus_strict l 1).ne h.symm)
    (le_of_not_gt fun l => (plus_strict l 1).ne h)

variable (fair : FairProduct V.toSets V.one j x b μ)
include fair

theorem extreme_codes (ev : BinaryEval V x d S F) : Extremes V x b μ F := by
  obtain ⟨u,cu,nu⟩ := tail_exists fair ev.dy 0 0 (ev.dy.pos 0) false
  obtain ⟨v,cv,nv⟩ := tail_exists fair ev.dy 0 0 (ev.dy.pos 0) true
  refine ⟨u,v,different_tails (n := 0) cu.2.2 cv.2.2,⟨cu.1,nu⟩,⟨cv.1,nv⟩,cu.2.2,cv.2.2,?_⟩
  intro t mt
  obtain ⟨_,hf,_⟩ := ev.reads _ mt
  have zero : PrefixValue V t 0 0 := ⟨_,hf,digit_start hf⟩
  rw [(extreme_iff ev mt).1,(extreme_iff ev mt).2]
  exact ⟨⟨fun h => tail_unique fair ⟨mt,zero,h⟩ cu,fun e => e.symm ▸ cu.2.2⟩,
    ⟨fun h => tail_unique fair ⟨mt,zero,h⟩ cv,fun e => e.symm ▸ cv.2.2⟩⟩

theorem boundary_codes (ev : BinaryEval V x d S F) (n a : N V) (h : a+1 < ev.dy.width n) :
    SharedBoundary V x b μ F n a (ev.dy.width n) := by
  obtain ⟨u,cu,nu⟩ := tail_exists fair ev.dy n a ((plus_incr a N.one_pos).trans h) true
  obtain ⟨v,cv,nv⟩ := tail_exists fair ev.dy n (a+1) h false
  have pu := (canonical_class ev cu.1 n (a+1)).mpr (.inr ⟨a,rfl,cu⟩)
  have pv := (canonical_class ev cv.1 n (a+1)).mpr (.inl cv)
  refine ⟨u,v,(different_tails (n := n) cv.2.2 cu.2.2).symm,⟨cu.1,nu⟩,⟨cv.1,nv⟩,cu,cv,
    principal_unique pu pv,?_⟩
  intro t mt
  constructor
  · intro p
    rcases (canonical_class ev mt n (a+1)).mp p with k|⟨j,e,k⟩
    · exact .inr (tail_unique fair k cv)
    obtain rfl := next_injective e
    exact .inl (tail_unique fair k cu)
  rintro (rfl|rfl)
  · exact pu
  exact pv

end
end IU11122

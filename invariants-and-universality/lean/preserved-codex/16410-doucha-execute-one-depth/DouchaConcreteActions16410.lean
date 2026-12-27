import DouchaOrderedActions16410

/-! Choose a concrete ranked action map from the checked four-way
one-depth interval schedule. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 43000000
set_option maxRecDepth 15000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

structure DepthActionPlan (M : ZFCModel.{0}) (n len ro lo hi active rights count plan : M.obj) : Prop where
  internal : ActionRoster M active rights count plan
  subset : M.sub active len
  rightLegal : ∀ i, M.mem i active → M.mem i rights → M.mem (LevelEnd M ro hi i) n
  leftLegal : ∀ i, M.mem i active → ¬M.mem i rights → LevelStart M ro lo i ≠ M.empty
  strictSplit : ∀ i j, M.mem i active → M.mem j active → M.mem i rights → ¬M.mem j rights →
    M.mem (LevelEnd M ro hi i) (LevelStart M ro lo j)
  activeScope : active = len ∨
    ∃ last, active = last ∧ len = M.succ last ∧ LevelStart M ro lo M.empty = M.empty ∧
      LevelEnd M ro hi last = n ∧
      ∀ i, M.mem i last → LevelEnd M ro hi i = LevelStart M ro lo (M.succ i)

/-- A real map on internal finite ranks. In the gapless full cover only
the last node is omitted, and every executable action remains legal. -/
theorem concrete_depth_action_plan {U : GroupCode M}
    {B n scan N space parent depth paths lo hi val level len A ro : M.obj}
    (hn : M.mem n M.omega) (positive : level ≠ M.empty)
    (T : InternalEvalTreeCode M U B n scan N space parent depth paths lo hi val)
    (D : DepthRoster M N depth lo hi level len A ro) :
    ∃ active rights count plan, DepthActionPlan M n len ro lo hi active rights count plan := by
  rcases depth_sweep_schedule hn positive T D with empty|right|left|⟨q,ql,pre,rest,gap⟩|⟨last,eq,first,final,adj,can⟩
  · obtain ⟨c,p,R⟩ := sorted_action_roster (A:=len) (rights:=len) D.length (fun _ h => h)
    exact ⟨len,len,c,p,R,fun _ h => h,fun i h _ => (M.laws.empty_spec i (empty ▸ h)).elim,
      fun _ h no => (no h).elim,fun _ _ _ j _ bad => (bad j).elim,.inl rfl⟩
  · obtain ⟨c,p,R⟩ := sorted_action_roster (A:=len) (rights:=len) D.length (fun _ h => h)
    exact ⟨len,len,c,p,R,fun _ h => h,fun i h _ => right i h,
      fun _ h no => (no h).elim,fun _ _ _ j _ bad => (bad j).elim,.inl rfl⟩
  · obtain ⟨c,p,R⟩ := sorted_action_roster (A:=len) (rights:=M.empty) D.length (fun _ h => h)
    exact ⟨len,M.empty,c,p,R,fun _ h => h,fun i _ h => (M.laws.empty_spec i h).elim,
      fun i h _ => left i h,fun i _ _ _ h _ => (M.laws.empty_spec i h).elim,.inl rfl⟩
  · have upto (j : M.obj) (jl : M.mem j len) (ng : ¬M.mem j q) : CutLE M q j := by
      rcases M.omega_ord.2.2 _ _ (M.omega_ord.1 _ D.length _ ql) (M.omega_ord.1 _ D.length _ jl) with e|h|h
      · exact .inl e
      · exact .inr h
      · exact (ng h).elim
    obtain ⟨c,p,R⟩ := sorted_action_roster (A:=len) (rights:=q) D.length (fun _ h => h)
    exact ⟨len,q,c,p,R,fun _ h => h,fun i _ h => pre i h,fun j jl ng => rest j jl (upto j jl ng),
      fun i j _ jl iq ng => gap i j iq jl (upto j jl ng),.inl rfl⟩
  · have sub : M.sub last len := fun _ h => eq.symm ▸ (M.mem_succ _ _).mpr (.inl h)
    obtain ⟨c,p,R⟩ := sorted_action_roster (rights:=last) D.length sub
    exact ⟨last,last,c,p,R,sub,fun i h _ => can i h,fun _ h no => (no h).elim,
      fun _ _ _ jl _ ng => (ng jl).elim,.inr ⟨last,rfl,eq,first,final,adj⟩⟩

end IU16410.DouchaMixed


import DouchaResiduePartition16410

/-! Actual graph language for components and direction of simple-row
actions. The observed exterior is in the very same maximal interval. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def RawResidueComponent (M : ZFCModel.{0})
    (z n top N depth paths lo hi node a b : M.obj) : Prop :=
  M.mem a n ∧ M.mem b top ∧ M.mem a b ∧
    (∀ j, M.mem j b → ¬M.mem j a → RawResidue M z N depth paths lo hi node j) ∧
    (∀ j, a = M.succ j → ¬RawResidue M z N depth paths lo hi node j) ∧
    ¬RawResidue M z N depth paths lo hi node b

theorem dRawResidueComponent (M : ZFCModel.{0})
    (z n top N depth paths lo hi node a b : Nat) :
    M.D (fun e => RawResidueComponent M (e z) (e n) (e top) (e N) (e depth) (e paths) (e lo) (e hi)
      (e node) (e a) (e b)) := by
  unfold RawResidueComponent
  exact (D.atom M a n).both ((D.atom M b top).both ((D.atom M a b).both
    ((D.every ((D.atom M 0 (b+1)).imp ((D.atom M 0 (a+1)).neg.imp
      (dRawResidue M (z+1) (N+1) (depth+1) (paths+1) (lo+1) (hi+1) (node+1) 0)))).both
    ((D.every ((D.succEq M (a+1) 0).imp
      (dRawResidue M (z+1) (N+1) (depth+1) (paths+1) (lo+1) (hi+1) (node+1) 0).neg)).both
    (dRawResidue M z N depth paths lo hi node b).neg))))

theorem raw_residue_component_iff {U : GroupCode M}
    {B n q N space parent depth paths lo hi val t a b : M.obj}
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (tn : M.mem t N) :
    RawResidueComponent M M.empty n (M.succ n) N depth paths lo hi t a b ↔
      ResidualComponent M n (NodeResidue M N depth paths lo hi t) a b := by
  constructor
  · rintro ⟨an,bt,ab,inside,prev,next⟩
    exact ⟨an,bt,ab,fun j jb ja => (raw_residue_iff U T tn).mp (inside j jb ja),
      fun j e hit => prev j e ((raw_residue_iff U T tn).mpr hit),
      fun hit => next ((raw_residue_iff U T tn).mpr hit)⟩
  · intro C
    exact ⟨C.loBound,C.hiBound,C.nonempty,fun j jb ja => (raw_residue_iff U T tn).mpr (C.every j jb ja),
      fun j e hit => C.before j e ((raw_residue_iff U T tn).mp hit),
      fun hit => C.after ((raw_residue_iff U T tn).mp hit)⟩

def RawSimpleRight (M : ZFCModel.{0})
    (z n top N depth paths lo hi flags i : M.obj) : Prop :=
  ∃ t a b s, M.mem t N ∧ RawResidueComponent M z n top N depth paths lo hi t a b ∧
    M.mem i b ∧ ¬M.mem i a ∧ M.mem s b ∧ ¬M.mem s a ∧ M.mem i s ∧ ¬M.atPair flags s z

theorem dRawSimpleRight (M : ZFCModel.{0})
    (z n top N depth paths lo hi flags i : Nat) :
    M.D (fun e => RawSimpleRight M (e z) (e n) (e top) (e N) (e depth) (e paths) (e lo) (e hi)
      (e flags) (e i)) := by
  unfold RawSimpleRight
  iterate 4 apply D.some
  exact (D.atom M 3 (N+4)).both ((dRawResidueComponent M (z+4) (n+4) (top+4) (N+4)
    (depth+4) (paths+4) (lo+4) (hi+4) 3 2 1).both
    ((D.atom M (i+4) 1).both ((D.atom M (i+4) 2).neg.both
    ((D.atom M 0 1).both ((D.atom M 0 2).neg.both
    ((D.atom M (i+4) 0).both (D.atPair M (flags+4) 0 (z+4)).neg))))))

def SimpleRight (M : ZFCModel.{0})
    (n flags N depth paths lo hi i : M.obj) : Prop :=
  ∃ t a b s, M.mem t N ∧ ResidualComponent M n (NodeResidue M N depth paths lo hi t) a b ∧
    M.mem i b ∧ ¬M.mem i a ∧ M.mem s b ∧ ¬M.mem s a ∧ M.mem i s ∧ M.app flags s ≠ M.empty

theorem raw_simple_right_iff {U : GroupCode M}
    {B n q N space parent depth paths lo hi val flags i : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (F : M.Map flags n M.two) :
    RawSimpleRight M M.empty n (M.succ n) N depth paths lo hi flags i ↔
      SimpleRight M n flags N depth paths lo hi i := by
  constructor
  · rintro ⟨t,a,b,s,tn,raw,ib,ia,sb,sa,is,nz⟩
    have C := (raw_residue_component_iff T tn).mp raw
    have sn := collapse_cut_below hn C.hiBound sb
    exact ⟨t,a,b,s,tn,C,ib,ia,sb,sa,is,fun eq => nz (eq ▸ (F.2 _ sn).2)⟩
  · rintro ⟨t,a,b,s,tn,C,ib,ia,sb,sa,is,nz⟩
    exact ⟨t,a,b,s,tn,(raw_residue_component_iff T tn).mpr C,ib,ia,sb,sa,is,fun eq => nz (map_at F eq)⟩

structure SimpleRowPlan (M : ZFCModel.{0})
    (n flags N depth paths lo hi active rights count ranks : M.obj) : Prop where
  actions : ∀ i, M.mem i active ↔ M.mem i n ∧ M.app flags i = M.empty
  rightActions : ∀ i, M.mem i rights ↔ M.mem i active ∧ SimpleRight M n flags N depth paths lo hi i
  ordered : ActionRoster M active rights count ranks

theorem simple_row_plan {U : GroupCode M}
    {B n q N space parent depth paths lo hi val flags : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (F : M.Map flags n M.two) :
    ∃ active rights count ranks, SimpleRowPlan M n flags N depth paths lo hi active rights count ranks := by
  obtain ⟨A,read⟩ := M.cut n (push flags (M.env M.empty)) (fun e => M.atPair (e 1) (e 0) (e 2))
    (D.atPair M 1 0 2)
  change ∀ i, M.mem i A ↔ M.mem i n ∧ M.atPair flags i M.empty at read
  have acts (i : M.obj) : M.mem i A ↔ M.mem i n ∧ M.app flags i = M.empty := by
    constructor
    · intro ia
      obtain ⟨hn,readF⟩ := (read i).mp ia
      exact ⟨hn,map_at F readF⟩
    · rintro ⟨hn,eq⟩
      exact (read i).mpr ⟨hn,eq ▸ (F.2 _ hn).2⟩
  obtain ⟨R,rd⟩ := M.cut A (push M.empty (push n (push (M.succ n)
    (push N (push depth (push paths (push lo (push hi (M.env flags)))))))))
    (fun e => RawSimpleRight M (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 8) (e 9) (e 0))
    (dRawSimpleRight M 1 2 3 4 5 6 7 8 9 0)
  change ∀ i, M.mem i R ↔ M.mem i A ∧ RawSimpleRight M M.empty n (M.succ n) N depth paths lo hi flags i at rd
  have rr (i : M.obj) := (rd i).trans (and_congr_right' (raw_simple_right_iff (i:=i) hn T F))
  obtain ⟨count,ranks,sort⟩ := sorted_action_roster (rights:=R) hn (fun i h => ((acts i).mp h).1)
  exact ⟨A,R,count,ranks,acts,rr,sort⟩

end IU16410.DouchaMixed

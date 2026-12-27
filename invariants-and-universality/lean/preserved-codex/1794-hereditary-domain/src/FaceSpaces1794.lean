import InternalPartitions1794

/-! Full old keys and tagged projections, with no restriction to a trace.
All spaces are ordinary sets in the same hereditary-name extension. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

open IU1632

def keys (Y : Type (u+1)) : Obj.{u} := .mk Y Raw.label

theorem keys_enum (Y : Type (u+1)) : Enumeration (keys Y) (@Raw.label Y) :=
  ⟨fun _ => PSet.mem_def,Raw.label_inj⟩

theorem ordinal_enum (τ : Ordinal.{u+1}) : Enumeration (ordPreset τ) (ordLabel τ) := by
  refine ⟨fun x => ?_,ordLabel_inj τ⟩
  conv => lhs; rw [ordPreset.eq_def]
  exact PSet.mem_def

structure Spaces where
  args : Obj.{u}
  rules : Obj.{u}
  reals : Obj.{u}
  outputs : Obj.{u}
  assignments : Obj.{u}
  catalogue : Obj.{u}

structure FullSpaces (U O K I A F : Obj.{u}) (s : Spaces.{u}) : Prop where
  args : s.args ∈ U
  rules : s.rules ∈ U
  reals : s.reals ∈ U
  outputs : s.outputs ∈ U
  assignments : s.assignments ∈ U
  catalogue : s.catalogue ∈ U
  subsets : FullSubsets U O s.reals
  arguments : FullFunctions U I K s.args
  decoderSet : FullFunctions U s.args s.reals s.rules
  tableSet : FullFunctions U A s.reals s.outputs
  labelSet : FullFunctions U F K s.assignments
  families : FullSubsets U s.rules s.catalogue
  lists : ∀ J ∈ U, ∃ L ∈ U, FullFunctions U J s.rules L

theorem Context.spaces (l : Context V C R g e k) (c : Collection V)
    {O K I A F : Obj.{u}} (ho : O ∈ V) (hk : K ∈ V) (hi : I ∈ V) (ha : A ∈ V) (hf : F ∈ V) :
    ∃ s, FullSpaces (byNames V C g) O K I A F s := by
  have old := PSet.subset_iff.mp (old_included l.d c l.c l.gen)
  obtain ⟨r,hr,real⟩ := l.powers (old ho)
  obtain ⟨u,hu,args⟩ := l.functions (old hi) (old hk)
  obtain ⟨d,hd,rules⟩ := l.functions hu hr
  obtain ⟨w,hw,out⟩ := l.functions (old ha) hr
  obtain ⟨m,hm,lab⟩ := l.functions (old hf) (old hk)
  obtain ⟨z,hz,cat⟩ := l.powers hd
  exact ⟨⟨u,d,r,w,m,z⟩,hu,hd,hr,hw,hm,hz,real,args,rules,out,lab,cat,
    fun _ hj => l.functions hj hd⟩

namespace Spaces
variable {I : Type (u+1)} [Nontrivial I] (s : Spaces.{u}) (X : I → Type (u+1)) (K : Obj.{u})

def AtPoint (D A F : Obj.{u}) (x : Tuple X) :=
  ∃ t ∈ s.args, ∃ y ∈ s.reals,
    pairSet (Raw.label (coord X x)) y ∈ A ∧
    (∀ i : I, ∃ b ∈ K, pairSet (Raw.label (tag X x i)) b ∈ F ∧
      pairSet (Raw.label i) b ∈ t) ∧ pairSet t y ∈ D

def Runs (D A F : Obj.{u}) := ∀ x : Tuple X, s.AtPoint X K D A F x
def Row (J W A : Obj.{u}) :=
  ∃ i ∈ J, ∃ D ∈ s.rules, pairSet i D ∈ W ∧ ∃ F ∈ s.assignments, s.Runs X K D A F
def Arrays (U J : Obj.{u}) :=
  ∃ W ∈ U, SetFunction J s.rules W ∧ ∀ A ∈ s.outputs, s.Row X K J W A
def Families (U J : Obj.{u}) :=
  ∃ S ∈ s.catalogue, ∃ W ∈ U, SetFunction J S W ∧
    (∀ D ∈ S, ∃ i ∈ J, pairSet i D ∈ W) ∧
    ∀ A ∈ s.outputs, ∃ D ∈ S, ∃ F ∈ s.assignments, s.Runs X K D A F

end Spaces

end IU1794.Extension.Internal.Ordinary.Total
end

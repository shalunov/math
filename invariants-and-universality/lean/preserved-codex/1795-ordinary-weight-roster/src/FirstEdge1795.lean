import InternalUnion1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Weight
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary IU1795.Ordinary.Normalize
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K J L W Y : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}

open Classical

/-- The well order only compares names. The name of the selected
subgraph is obtained by cutting the given relation, including all
representatives of a pair whose second coordinate has a first name. -/
def earlier (a x y z : Name B) :=
  if WellOrderingRel z y then mem (pair x z) a else ⊥

theorem earlier_truth (a x y z : Name B) :
    Truth (earlier a x y z) (fun _ G => WellOrderingRel z y ∧ In G (pair x z) a) := by
  apply Eventually.of_forall
  intro M G
  unfold earlier
  split
  · rename_i h
    exact ⟨fun e => ⟨h,e⟩,And.right⟩
  rename_i h
  exact ⟨fun e => (G.bot e).elim,fun e => (h e.1).elim⟩

def firstEdge (a t : Name B) :=
  ⨆ x : Name B, ⨆ y : Name B, beq t (pair x y) ⊓ (⨆ z, earlier a x y z)ᶜ

def trim (a : Name B) := cut a (firstEdge a)

theorem trim_truth (a t : Name B) :
    Truth (mem t (trim a)) (fun M G => In G t a ∧
      ∃ x : Name B, Own M x ∧ ∃ y : Name B, Own M y ∧ Same G t (pair x y) ∧
        ¬∃ z, Own M z ∧ WellOrderingRel z y ∧ In G (pair x z) a) := by
  have h (u v : Name B) : beq u v ⊓ firstEdge a u ≤ firstEdge a v := by
    unfold firstEdge
    rw [inf_iSup_eq]
    refine iSup_le fun x => le_iSup_of_le x ?_
    rw [inf_iSup_eq]
    exact iSup_le fun y => le_iSup_of_le y (le_inf
      ((le_inf (inf_le_left.trans_eq (beq_symm _ _))
        (inf_le_right.trans inf_le_left)).trans (beq_trans _ _ _))
      (inf_le_right.trans inf_le_right))
  rw [trim,mem_cut _ _ h]
  exact (Truth.atom _).and (Truth.some fun x => Truth.some fun y =>
    (Truth.atom _).and (Truth.some (earlier_truth a x y)).neg)

def Eligible (m : Interpretation G κ θ) (r i : S.{u}) (v : Name B) :=
  ∃ t, Full.Ref m v t ∧ pairSet i t ∈ r

def First (m : Interpretation G κ θ) (r i j : S.{u}) :=
  ∃ v : Name B, Full.Ref m v j ∧ ¬∃ z, WellOrderingRel z v ∧ Eligible m r i z

theorem first_unique {r i j k : S.{u}} (u : First m r i j) (v : First m r i k)
    (e : pairSet i j ∈ r) (f : pairSet i k ∈ r) : j.Equiv k := by
  obtain ⟨x,hx,a⟩ := u
  obtain ⟨y,hy,b⟩ := v
  rcases trichotomous_of WellOrderingRel x y with p | rfl | p
  · exact (b ⟨x,p,j,hx,e⟩).elim
  · exact (eqRef hx hy).mp (G.mono (beq_refl _).ge G.top)
  exact (a ⟨y,p,k,hy,f⟩).elim

theorem first_exists (c : Frame V m) {r i j : S.{u}} (hj : j ∈ V)
    (e : pairSet i j ∈ r) : ∃ t, pairSet i t ∈ r ∧ First m r i t := by
  let s : Set (Name B) := {v | Eligible m r i v}
  obtain ⟨v,hv⟩ := c.name hj
  have ne : s.Nonempty := ⟨v,j,hv,e⟩
  have wf : WellFounded (@WellOrderingRel (Name B)) := WellOrderingRel.isWellOrder.wf
  obtain ⟨t,ht,p⟩ := wf.min_mem s ne
  exact ⟨t,p,_,ht,fun ⟨_,lt,el⟩ => wf.not_lt_min s el lt⟩

end IU1795.Ordinary.Weight
end

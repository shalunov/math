import CohenInitial1794

/-! The initial ordinals in the fixed case. The limit index uses a ground graph enumerating the infinite initials below K. The finite positive alephs have the same supremum as the finite alephs. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {Θ : Obj.{u}}

def NextInitial (V a b : Obj.{u}) :=
  a ∈ b ∧ SetInitial V b ∧ ∀ x ∈ b, a ∈ x → ¬SetInitial V x

def GroundGCH (V : Obj.{u}) :=
  ∀ a ∈ V, ∀ b ∈ V, OrdinalDomain a → OrdinalDomain b → omegaCode ⊆ a →
    SetInitial V a → NextInitial V a b → IsPowerOrdinal V a b

def AlephOmega (V M Θ : Obj.{u}) :=
  NextInitial V omegaCode M ∧ SetInitial V Θ ∧
    ∃ b : ℕ → Obj.{u}, OldSequence V Θ b ∧ b 0 = M ∧ ∀ n, NextInitial V (b n) (b (n+1))

structure LimitAleph (V M K : Obj.{u}) : Prop where
  ground : K ∈ V
  ordinal : OrdinalDomain K
  initial : SetInitial V K
  index : M ∈ K
  path : ∃ F ∈ V, SetFunction M K F ∧
    (∀ x ∈ K, (∃ i ∈ M, pairSet i x ∈ F) ↔ omegaCode ⊆ x ∧ SetInitial V x) ∧
    (∀ i ∈ M, ∀ j ∈ M, ∀ x ∈ K, ∀ y ∈ K, pairSet i x ∈ F → pairSet j y ∈ F →
      (i ∈ j ↔ x ∈ y)) ∧
    ∀ x ∈ K, ∃ i ∈ M, ∃ y ∈ K, pairSet i y ∈ F ∧ x ∈ y

theorem NextInitial.at_most (h : NextInitial V a b) (d : Ground V) (hb : b ∈ V)
    (ord : OrdinalDomain b) (hx : x ∈ b) : SetAtMost V x a := by
  have hv := d.trans hb hx
  obtain ⟨i,⟨hi,le⟩,min⟩ := PSet.mem_wf.has_min
    {i : Obj.{u} | i ∈ b ∧ SetAtMost V x i} ⟨x,hx,d.self_le hv⟩
  have iv := d.trans hb hi
  have init : SetInitial V i := fun j hj t =>
    min j ⟨ord.trans hi hj,d.compose hv iv (d.trans iv hj) le t⟩ hj
  have sub := ((ord.element hi).sub_or_mem (ord.element h.1)).resolve_right
    (fun l => h.2.2 _ hi l init)
  exact d.compose hv iv (d.trans hb h.1) le (d.inclusion iv (d.trans hb h.1) sub)

theorem AlephOmega.beth (a : AlephOmega V M Θ) (d : Ground V) (h : GroundGCH V) :
    BethOmega V M Θ := by
  obtain ⟨m,_,b,t,z,q⟩ := a
  subst M
  have v (n) := d.trans t.ground (t.inside n)
  have o (n) := t.ordinal.element (t.inside n)
  have r (n) : omegaCode ∈ b n ∧ SetInitial V (b n) := by
    induction n with
    | zero => exact ⟨m.1,m.2.1⟩
    | succ n ih => exact ⟨(o _).trans (q n).1 ih.1,(q n).2.1⟩
  exact ⟨b,t,rfl,fun n => h _ (v n) _ (v _) (o _) (o _)
    (PSet.subset_iff.mpr fun _ e => (o n).trans (r n).1 e) (r n).2 (q n)⟩

end IU1794.Extension.Internal.Ordinary.Total
end

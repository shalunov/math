import GroundEncoding1794

/-! Read all ordinary ground names back. The filter here is literally
the one on P, including in the regular-open case. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I P : Type u} [CompleteBooleanAlgebra B] [Preorder P] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

variable (e : Presentation P B)

def Faithful (H : FilterOn M P) :=
  ∀ p : P, Has M p → (∃ q ∈ H.carrier, e.image q ≤ e.image p) → p ∈ H.carrier

theorem faithful_positive (H : FilterOn M (Positive B)) : Faithful (positive B) H :=
  fun p hp ⟨q,hq,h⟩ => H.upward q hq p hp h

open EastonGround in
theorem faithful_regular :
    ∀ᶠ M in club, ∀ H : FilterOn M P, Faithful (regular P) H := by
  let D (p : P) := {q : P | q ≤ p ∨ ¬ ∃ t, t ≤ q ∧ t ≤ p}
  have hd (p) : Dense (D p) := by
    intro q
    by_cases h : ∃ t, t ≤ q ∧ t ≤ p
    · obtain ⟨t,ht,ht'⟩ := h
      exact ⟨_,Or.inl ht',ht⟩
    · exact ⟨_,Or.inr h,le_rfl⟩
  filter_upwards [diagonalS fun p => has (D p)] with M hm H p hp h
  obtain ⟨r,hr,hrp⟩ := h
  obtain ⟨q,hq,hq'⟩ := H.meets _ (hm p hp) (hd p)
  rcases hq' with hqp | hqp
  · exact H.upward _ hq _ hp hqp
  obtain ⟨s,_,hsr,hsq⟩ := H.directed _ hr _ hq
  have h' : condition s ≤ condition p := (condition_mono hsr).trans hrp
  obtain ⟨t,ht,ht'⟩ := (lower_mem_double (principalDown P p) s).mp
    ((condition_le_iff _ _).mp h') s le_rfl
  exact (hqp ⟨t,ht.trans hsq,ht'⟩).elim

abbrev SmallSlots (P : Type u) (a : PSet.{u}) := Slots (@Raw.label P) a

def readName : PSet.{u} → Name B :=
  PSet.mem_wf.transGen.fix (C := fun _ => Name B) fun a rec =>
    .sup (SmallSlots P a) (fun s => rec _ s.lt) (fun s => e.image s.cond)

structure Reading (M : Hull.{u}) : Prop where
  read : ∀ a : PSet.{u}, Own M a → Own M (readName e a)
  part : ∀ a : PSet.{u}, Own M a → ∀ s : SmallSlots P a, Has M s →
    Own M s.child ∧ Has M s.cond
  choose : ∀ a : PSet.{u}, Own M a → ∀ b : PSet.{u}, Own M b → ∀ p : P, Has M p →
    groundPair b (Raw.label p) ∈ a → ∃ s : SmallSlots P a,
      Has M s ∧ s.cond = p ∧ b.Equiv s.child

theorem reading : ∀ᶠ M in club, Reading e M := by
  refine ((diagonal fun a => own (readName e a)).and
    ((diagonal fun a => diagonalS fun s : SmallSlots P a =>
      (own s.child).and (has s.cond)).and ?_)).mono fun _ h => ⟨h.1,h.2.1,h.2.2⟩
  apply diagonal
  intro a
  apply diagonal
  intro b
  apply diagonalS
  intro p
  by_cases h : groundPair b (Raw.label p) ∈ a
  · obtain ⟨s,hs,es⟩ := Slots.select h
    exact (has s).mono fun _ h' _ => ⟨_,h',hs,es⟩
  · exact Eventually.of_forall fun _ he => (h he).elim

variable {e} {H : FilterOn M P}
theorem read_mem (d : Reading e M) (f : Faithful e H) {a : PSet.{u}} (ha : Own M a)
    (z : SetObj.{u}) :
    z ∈ eval e H (readName e a) ↔ ∃ s : SmallSlots P a, Has M s ∧ s.cond ∈ H.carrier ∧
      z.Equiv (eval e H (readName e s.child)) := by
  rw [show readName e a = Name.sup (SmallSlots P a) (fun s => readName e s.child)
    (fun s => e.image s.cond) from WellFounded.fix_eq _ _ _,eval_mem]
  constructor
  · rintro ⟨s,hs,hp,ez⟩
    exact ⟨s,hs,f _ (d.part _ ha _ hs).2 hp,ez⟩
  · rintro ⟨s,hs,hp,ez⟩
    exact ⟨s,hs,⟨_,hp,le_rfl⟩,ez⟩

namespace Chart
variable {m : Interpretation G κ θ} (c : Chart e H m) (d : Coding e M)
  (r : Reading e M) (f : Faithful e H)
include c d

theorem oldEntry {a b : PSet.{u}} {p : P} (ha : Own M a) (hb : Own M b) (hp : Has M p) :
    groundPair (old M b) (key M p) ∈ old M a ↔ groundPair b (Raw.label p) ∈ a := by
  exact (PSet.Mem.congr_left (c.oldPair hb (d.label _ hp))).symm.trans
    (c.oldMem (c.cl.pairs _ hb _ (d.label _ hp)) ha)

include r f
theorem eval_read {a : PSet.{u}} (ha : Own M a) :
    (eval e H (readName e a)).Equiv (val H (old M a)) := by
  induction a using PSet.mem_wf.transGen.induction with
  | h a ih =>
    apply PSet.Mem.ext
    intro z
    rw [read_mem r f ha,val_mem]
    constructor
    · rintro ⟨s,hs,hp,ez⟩
      obtain ⟨hb,hq⟩ := r.part _ ha s hs
      exact ⟨_,_,(c.oldEntry d ha hb hq).mpr s.entry,hp,ez.trans (ih _ s.lt hb)⟩
    · rintro ⟨b,p,hbp,hp,ez⟩
      have h₁ := c.cl.down ((base_mem _).mpr ⟨_,ha,.refl _⟩) hbp
      have h₂ := c.cl.down h₁ (show ({b} : SetObj.{u}) ∈ groundPair b (key M p)
        from PSet.mem_pair.mpr (Or.inl (.refl _)))
      obtain ⟨t,ht,et⟩ := (base_mem b).mp (c.cl.down h₂ (PSet.mem_singleton.mpr (.refl _)))
      have he := (PSet.Mem.congr_left (pairSet_congr et (.refl (key M p)))).mp hbp
      have hs := H.inside _ hp
      obtain ⟨s,hs',eq,es⟩ := r.choose _ ha _ ht _ hs ((c.oldEntry d ha ht hs).mp he)
      have ho := (r.part _ ha _ hs').1
      have eb := et.trans ((c.oldEq ht ho).mpr es)
      exact ⟨s,hs',eq.symm ▸ hp,(ez.trans (val_congr H eb)).trans (ih _ s.lt ho).symm⟩

theorem range (z : SetObj.{u}) : z ∈ extension H ↔ ∃ a : Name B, Own M a ∧
    z.Equiv (eval e H a) := by
  constructor
  · intro hz
    obtain ⟨b,hb,_,ez⟩ := (extension_mem _ _).mp hz
    obtain ⟨a,ha,eb⟩ := (base_mem _).mp hb
    exact ⟨_,r.read a ha,(ez.trans (val_congr H eb)).trans (c.eval_read d r f ha).symm⟩
  · rintro ⟨a,ha,ez⟩
    exact (PSet.Mem.congr_left ez).mpr (c.eval_in d ha)

theorem universeEq : (extension H).Equiv m.U := by
  apply PSet.Mem.ext
  intro z
  rw [c.range d r f]
  constructor
  · rintro ⟨a,ha,ez⟩
    exact Full.inside m ⟨ha,ez.trans (c.evaluated ha)⟩
  · intro hz
    obtain ⟨a,ha,ez⟩ := Full.represented m hz
    exact ⟨_,ha,ez.trans (c.evaluated ha).symm⟩

end Chart
end IU1794.Extension.Internal.Ordinary
end

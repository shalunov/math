import IUGregoryActualPosetROCore
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Finite.Basic

open Set Function Order
open scoped Classical

namespace InvariantsUniversality.GregoryCollapse

universe u
open EastonGround

/-- Literal finite injective tuples from the ground set; a stronger
condition extends the old tuple at the right end, not at arbitrary slots. -/
structure CollapseCondition (D : Type u) where
  width : ℕ
  read : Fin width→D
  faithful : Injective read

namespace CollapseCondition
variable {D : Type u}

def EndExtends (q p : CollapseCondition D) : Prop :=
  ∃ h : p.width≤q.width,∀ i,q.read (Fin.castLE h i)=p.read i

instance : Preorder (CollapseCondition D) where
  le := EndExtends
  le_refl p := ⟨le_rfl,fun _=>rfl⟩
  le_trans q r p hqr hrp := by
    obtain ⟨h₁,e₁⟩ := hqr
    obtain ⟨h₂,e₂⟩ := hrp
    exact ⟨h₂.trans h₁,fun i=>(e₁ (Fin.castLE h₂ i)).trans (e₂ i)⟩

def empty : CollapseCondition D := ⟨0,Fin.elim0,fun i=>Fin.elim0 i⟩

theorem old_slot {q p : CollapseCondition D} (h : q≤p) (n : ℕ)
    (hp : n<p.width) : ∃ hq : n<q.width,q.read ⟨n,hq⟩=p.read ⟨n,hp⟩ := by
  obtain ⟨w,hw⟩ := h
  exact ⟨lt_of_lt_of_le hp w,hw ⟨n,hp⟩⟩

def snoc (p : CollapseCondition D) (a : D) (h : a∉range p.read) :
    CollapseCondition D :=
  ⟨p.width+1,Fin.snoc p.read a,Fin.snoc_injective_of_injective p.faithful h⟩

theorem snoc_le (p : CollapseCondition D) (a : D) (h : a∉range p.read) :
    p.snoc a h≤p := by
  refine ⟨Nat.le_succ _,?_⟩
  intro i
  change (Fin.snoc (α:=fun _ : Fin (p.width+1)=>D) p.read a) i.castSucc=p.read i
  exact @Fin.snoc_castSucc p.width (fun _=>D) a p.read i

theorem snoc_new_slot (p : CollapseCondition D) (a : D) (h : a∉range p.read) :
    (p.snoc a h).read (Fin.last p.width)=a :=
  @Fin.snoc_last p.width (fun _=>D) a p.read

theorem fresh [Infinite D] (p : CollapseCondition D) : ∃ a,a∉range p.read := by
  obtain ⟨a,_,ha⟩ := (Set.infinite_univ : (univ : Set D).Infinite).exists_notMem_finset
    ((Finset.univ : Finset (Fin p.width)).image p.read)
  refine ⟨a,?_⟩
  rintro ⟨j,rfl⟩
  exact ha (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)

theorem dense_width [Infinite D] (n : ℕ) (p : CollapseCondition D) :
    ∃ q≤p,n<q.width := by
  induction n generalizing p with
  | zero =>
    obtain ⟨a,ha⟩ := p.fresh
    exact ⟨p.snoc a ha,p.snoc_le a ha,Nat.zero_lt_succ _⟩
  | succ n ih =>
    obtain ⟨q,hq,hn⟩ := ih p
    obtain ⟨a,ha⟩ := q.fresh
    exact ⟨q.snoc a ha,(q.snoc_le a ha).trans hq,Nat.succ_lt_succ hn⟩

def Slot (p : CollapseCondition D) (n : ℕ) (a : D) : Prop :=
  ∃ h : n<p.width,p.read ⟨n,h⟩=a

theorem slot_down {p q : CollapseCondition D} (hqp : q≤p) {n : ℕ} {a : D} :
    p.Slot n a → q.Slot n a := by
  rintro ⟨h,e⟩
  obtain ⟨h',he'⟩ := old_slot hqp n h
  exact ⟨h',he'.trans e⟩

theorem dense_hit (a : D) (p : CollapseCondition D) :
    ∃ q≤p,∃ n,q.Slot n a := by
  by_cases h : a∈range p.read
  · obtain ⟨i,e⟩ := h
    exact ⟨p,le_rfl,i.val,i.isLt,e⟩
  · exact ⟨p.snoc a h,p.snoc_le a h,p.width,Nat.lt_succ_self _,p.snoc_new_slot a h⟩

theorem slot_single (p : CollapseCondition D) (n : ℕ) {a b : D}
    (ha : p.Slot n a) (hb : p.Slot n b) : a=b := by
  obtain ⟨_,ea⟩ := ha
  obtain ⟨_,eb⟩ := hb
  exact ea.symm.trans eb

theorem slot_inj (p : CollapseCondition D) {n m : ℕ} (a : D)
    (hn : p.Slot n a) (hm : p.Slot m a) : n=m := by
  obtain ⟨_,en⟩ := hn
  obtain ⟨_,em⟩ := hm
  exact congrArg Fin.val (p.faithful (en.trans em.symm))

def slotEvent (n : ℕ) (a : D) : PosetRO (CollapseCondition D) :=
  regularOpenOfLower {p | p.Slot n a} (fun _ _ hq hP=>slot_down hq hP)

theorem slotEvent_read (n : ℕ) (a : D) (p : CollapseCondition D) :
    p∈roSet (slotEvent n a) ↔ ∀ q≤p,∃ r≤q,r.Slot n a := by
  exact mem_regularOpenOfLower _ _ _

theorem slot_to_event {n : ℕ} {a : D} {p : CollapseCondition D} (h : p.Slot n a) :
    p∈roSet (slotEvent n a) :=
  (slotEvent_read n a p).mpr fun q hq=>⟨q,le_rfl,slot_down hq h⟩

theorem slotEvent_exact_of_old {p : CollapseCondition D} {n : ℕ} {a : D}
    (h : n<p.width) : p∈roSet (slotEvent n a) ↔ p.read ⟨n,h⟩=a := by
  constructor
  · intro H
    obtain ⟨q,hqp,hv⟩ := ((slotEvent_read n a p).mp H) p le_rfl
    exact slot_single q n (slot_down hqp ⟨h,rfl⟩) hv
  · intro H
    exact slot_to_event ⟨h,H⟩

theorem slotEvent_incompatible {n m : ℕ} {a b : D}
    (never : ∀ p : CollapseCondition D,p.Slot n a→p.Slot m b→False) :
    Disjoint (slotEvent n a) (slotEvent m b) := by
  apply disjoint_iff_inf_le.mpr
  change ∀ p,p∈roSet (slotEvent n a⊓slotEvent m b)→
    p∈roSet (⊥ : PosetRO (CollapseCondition D))
  intro p h
  obtain ⟨hN,hM⟩ := (roSet_inf (slotEvent n a) (slotEvent m b) p).mp h
  obtain ⟨q,hqp,hA⟩ := (slotEvent_read n a p).mp hN p le_rfl
  obtain ⟨r,hrq,hB⟩ := (slotEvent_read m b p).mp hM q hqp
  exact (never r (slot_down hrq hA) hB).elim

theorem slotEvents_partition [Infinite D] (n : ℕ) :
    (⨆ a : D,slotEvent n a)=⊤ ∧
      ∀ a b : D,a≠b→Disjoint (slotEvent n a) (slotEvent n b) := by
  constructor
  · apply eq_top_of_all_roSet
    intro p
    apply (roSet_iSup_any _ p).mpr
    intro q _
    obtain ⟨r,hr,w⟩ := dense_width n q
    exact ⟨r,hr,r.read ⟨n,w⟩,slot_to_event ⟨w,rfl⟩⟩
  · intro a b h
    exact slotEvent_incompatible fun p hA hB=>h (slot_single p n hA hB)

theorem groundEvents_partition (a : D) :
    (⨆ n : ℕ,slotEvent n a)=⊤ ∧
      ∀ n m : ℕ,n≠m→Disjoint (slotEvent n a) (slotEvent m a) := by
  constructor
  · apply eq_top_of_all_roSet
    intro p
    apply (roSet_iSup_any _ p).mpr
    intro q _
    obtain ⟨r,hr,n,h⟩ := dense_hit a q
    exact ⟨r,hr,n,slot_to_event h⟩
  · intro n m h
    exact slotEvent_incompatible fun p hN hM=>h (slot_inj p a hN hM)

def groundBitEvent (e : D→ℕ→Bool) (n b : ℕ) : PosetRO (CollapseCondition D) :=
  ⨆ a : {a : D // e a b=true},slotEvent n a.val

theorem groundBitEvent_exact_of_old (e : D→ℕ→Bool) {p : CollapseCondition D}
    {n b : ℕ} (h : n<p.width) :
    p∈roSet (groundBitEvent e n b) ↔ e (p.read ⟨n,h⟩) b=true := by
  constructor
  · intro hp
    obtain ⟨q,hqp,v,hV⟩ := (roSet_iSup_any _ p).mp hp p le_rfl
    obtain ⟨hq,eq⟩ := old_slot hqp n h
    have hE := (slotEvent_exact_of_old hq).mp hV
    rw [←eq,hE]
    exact v.property
  · intro hp
    let a : {a : D // e a b=true} := ⟨p.read ⟨n,h⟩,hp⟩
    have hA : p∈roSet (slotEvent n a.val) := slot_to_event ⟨h,rfl⟩
    exact (condition_le_iff _ _).mp
      (((condition_le_iff _ _).mpr hA).trans
        (le_iSup (fun x : {a : D // e a b=true}=>slotEvent n x.val) a))

end CollapseCondition

#print axioms CollapseCondition.slotEvent_exact_of_old
#print axioms CollapseCondition.slotEvents_partition
#print axioms CollapseCondition.groundEvents_partition
#print axioms CollapseCondition.groundBitEvent_exact_of_old

end InvariantsUniversality.GregoryCollapse

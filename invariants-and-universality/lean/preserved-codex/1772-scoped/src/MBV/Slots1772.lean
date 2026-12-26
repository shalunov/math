import MBV.Frame1772
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround
variable {P V T : Type u} [Preorder P]
local notation "B" => PosetRO P

structure LocalList (D : V → B) (T : Type u) where
  piece : B
  read : T → V → B
  single : ∀ i y z, y ≠ z → Disjoint (read i y) (read i z)
  covers : ∀ y, piece ⊓ D y ≤ ⨆ i, read i y

def upperDegree (D : V → B) (T : Type u) : B :=
  ⨆ a : LocalList D T, a.piece

theorem ReverseNeighbors.upper {c : B} {G H : BooleanSimpleGraph B V} {x v : V}
    (h : ReverseNeighbors c G H x v) (short : #{z | G.bit x z ≠ ⊥} ≤ #T) :
    c ≤ upperDegree (H.bit v) T := by
  classical
  obtain ⟨g,hg,hi,_⟩ := h
  let S := {z | G.bit x z ≠ ⊥}
  obtain ⟨e⟩ := (Cardinal.le_def S T).mp short
  let read (i : T) (y : V) := ⨆ z : {z : S // e z = i}, c ⊓ g y z.val.val
  have single (i : T) (y y' : V) (ne : y ≠ y') : Disjoint (read i y) (read i y') := by
    apply disjoint_iff_inf_le.2
    unfold read
    rw [iSup_inf_eq]
    apply iSup_le
    intro a
    rw [inf_iSup_eq]
    apply iSup_le
    intro b
    have eq : b.val = a.val := e.injective (b.property.trans a.property.symm)
    rw [eq]
    exact (inf_le_inf le_rfl inf_le_right).trans (hi y y' a.val.val ne).le
  have cov (y : V) : c ⊓ H.bit v y ≤ ⨆ i, read i y := by
    apply (le_inf inf_le_left (hg y)).trans
    rw [inf_iSup_eq]
    apply iSup_le
    intro z
    by_cases hz : G.bit x z = ⊥
    · rw [hz,inf_bot_eq,inf_bot_eq]
      exact bot_le
    let a : S := ⟨z,hz⟩
    exact le_iSup_of_le (e a) (le_iSup_of_le (⟨a,rfl⟩ : {b : S // e b = e a})
      (inf_le_inf le_rfl inf_le_left))
  exact le_iSup (fun a : LocalList (H.bit v) T => a.piece) ⟨c,read,single,cov⟩

private theorem separate {A : Type u} (f : A → B) :
    ∃ d : A → B, (⨆ i, d i) = (⨆ i, f i) ∧ (∀ i, d i ≤ f i) ∧
      ∀ i j, i ≠ j → Disjoint (d i) (d j) := by
  let I := DeltaCount.Stage #A
  let e : I ≃ A := Classical.choice (Cardinal.eq.mp (mk_ord_toType #A))
  let w := leastRead (f ∘ e)
  refine ⟨w ∘ e.symm,?_,?_,fun _ _ h => leastRead_disjoint _ (fun he => h (e.symm.injective he))⟩
  · calc
      (⨆ i, w (e.symm i)) = ⨆ i, w i := e.symm.surjective.iSup_comp w
      _ = ⨆ i, f (e i) := leastRead_cover _
      _ = ⨆ i, f i := e.surjective.iSup_comp f
  · intro i
    change leastRead (f ∘ e) (e.symm i) ≤ f i
    exact (inf_le_left : leastRead (f ∘ e) (e.symm i) ≤ f (e (e.symm i))).trans_eq
      (congrArg f (e.apply_symm_apply i))

/-- One partial injective enumeration, chosen from the host alone. -/
structure Ports (D : V → B) (T : Type u) where
  atSlot : T → V → B
  single : ∀ i y z, y ≠ z → Disjoint (atSlot i y) (atSlot i z)
  once : ∀ y i j, i ≠ j → Disjoint (atSlot i y) (atSlot j y)
  exactList : ∀ y, (⨆ i, atSlot i y) = upperDegree D T ⊓ D y

theorem ports_exist (D : V → B) (T : Type u) : Nonempty (Ports D T) := by
  classical
  obtain ⟨d,ht,hl,hd⟩ := separate (fun a : LocalList D T => a.piece)
  let m (i : T) (y : V) := ⨆ a : LocalList D T, d a ⊓ a.read i y
  have single (i : T) (y z : V) (ne : y ≠ z) : Disjoint (m i y) (m i z) := by
    apply disjoint_iff_inf_le.2
    unfold m
    rw [iSup_inf_eq]
    apply iSup_le
    intro a
    rw [inf_iSup_eq]
    apply iSup_le
    intro b
    rcases eq_or_ne a b with rfl|h
    · exact (inf_le_inf inf_le_right inf_le_right).trans (disjoint_iff_inf_le.1 (a.single i y z ne))
    exact (inf_le_inf inf_le_left inf_le_left).trans (disjoint_iff_inf_le.1 (hd a b h))
  let t (y : V) (i : T) := (upperDegree D T ⊓ D y) ⊓ m i y
  have eq (y : V) : (⨆ i, t y i) = upperDegree D T ⊓ D y := by
    unfold t
    rw [← inf_iSup_eq, inf_eq_left]
    unfold upperDegree
    rw [← ht,iSup_inf_eq]
    apply iSup_le
    intro a
    apply (le_inf inf_le_left ((inf_le_inf (hl a) le_rfl).trans (a.covers y))).trans
    rw [inf_iSup_eq]
    exact iSup_mono fun i => le_iSup (fun b => d b ⊓ b.read i y) a
  choose f hf hu hdis using fun y => separate (t y)
  refine ⟨fun i y => f y i,?_,hdis,fun y => (hf y).trans (eq y)⟩
  intro i y z ne
  exact (single i y z ne).mono ((hu y i).trans inf_le_right) ((hu z i).trans inf_le_right)

def ports (D : V → B) (T : Type u) : Ports D T := Classical.choice (ports_exist D T)

#print axioms ReverseNeighbors.upper
#print axioms ports_exist
end MixedBV
end

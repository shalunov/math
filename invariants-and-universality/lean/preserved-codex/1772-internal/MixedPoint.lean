import MixedCounting
/-! Mixing witnesses of family membership and maps. The answers involve
one actual name for the chosen index and one for the embedding. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Internal
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P : Type u} [Preorder P] {J K : Type u} {r : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "V" => DeltaCount.Stage r
local notation "L" => (ordLabel r.ord)
local notation "M" => BooleanSimpleGraph B V
variable {c d : PosetRO P}


variable {m : Mode r} {X Y : Graph P r} {F : Family r J d}

theorem Embeds.cut {a : B} (h : Embeds m a X Y) (le : c ≤ a) : Embeds m c X Y := by
  obtain ⟨E,_,ht,hf⟩ := h
  let f := rows X Y a E
  let g (x i : V) := c ⊓ f x i
  have hg : Supported c X Y g := fun _ _ =>
    le_inf (le_inf inf_le_left (inf_le_right.trans (inf_le_left.trans
      (inf_le_left.trans inf_le_right)))) (inf_le_right.trans (inf_le_left.trans inf_le_right))
  refine ⟨relation X Y g,?_⟩
  dsimp only
  rw [rows_exact hg,beq_refl]
  refine ⟨le_top,?_,hf.cut le (fun _ _ => inf_le_right.trans inf_le_right)⟩
  intro x
  unfold g
  rw [← inf_iSup_eq]
  exact le_inf inf_le_left ((inf_le_inf le le_rfl).trans (ht x))

def Witness (m : Mode r) (a : B) (X Y : Graph P r) (E : N) : Prop :=
  let f := rows X Y a E
  a ≤ beq E (relation X Y f) ∧
    (∀ x, a ⊓ X.pts.live x ≤ ⨆ i, f x i) ∧ m.Preserves a X.mat Y.mat f

structure Application (m : Mode r) (F : Family r J d) (X : Graph P r) where
  i : J
  a : B
  atIndex : a ≤ F.idx.live i
  E : N
  valid : Witness m a X (F.values i) E

def available (m : Mode r) (F : Family r J d) (X : Graph P r) : B :=
  ⨆ w : Application m F X, w.a

def answers (m : Mode r) (F : Family r J d) (X : Graph P r) (z E : N) : B :=
  ⨆ w : Application m F X, w.a ⊓ beq z (F.idx.val w.i) ⊓ beq E w.E

theorem answers_le (z E : N) : answers m F X z E ≤ available m F X :=
  iSup_le fun w => le_iSup_of_le w (inf_le_left.trans inf_le_left)

theorem answers_mem (z E : N) : answers m F X z E ≤ mem z F.domain := by
  refine iSup_le fun w => (le_inf ?_ ?_).trans
    (mem_congr_item (F.idx.val w.i) z F.domain)
  · exact inf_le_left.trans (inf_le_right.trans (beq_symm _ _).le)
  · exact inf_le_left.trans (inf_le_left.trans (w.atIndex.trans (F.idx.member _)))

theorem area_ne {b a : B} (h : ¬ b ≤ a) : b ⊓ aᶜ ≠ ⊥ := by
  intro e
  apply h
  calc
    b = b ⊓ (a ⊔ aᶜ) := by rw [sup_compl_eq_top,inf_top_eq]
    _ ≤ a := by rw [inf_sup_left,e,sup_bot_eq]; exact inf_le_right

theorem Receives.area (h : Receives m F) (hx : Guest m X c) :
    d ⊓ c ≤ available m F X := by
  by_contra hn
  apply area_ne hn
  apply bot_unique
  intro p hp
  have sub := (condition_le_iff _ _).mpr hp
  obtain ⟨q,hq,i,hi,E,hE⟩ := h.2 X c hx p (sub.trans (inf_le_left.trans inf_le_left))
    (sub.trans (inf_le_left.trans inf_le_right))
  have here : condition q ≤ available m F X :=
    le_iSup_of_le (⟨i,condition q,hi,E,hE⟩ : Application m F X) le_rfl
  exact (roSet_bot q ((condition_le_iff _ _).mp ((le_inf here
    ((condition_mono hq).trans (sub.trans inf_le_right))).trans_eq inf_compl_eq_bot))).elim

structure Patch (P : Type u) [Preorder P] (m : Mode r) where
  I : Type u
  mask : I → PosetRO P
  apart : ∀ i j, i ≠ j → Disjoint (mask i) (mask j)
  context : I → PosetRO P
  sub : ∀ i, mask i ≤ context i
  x : I → Graph P r
  legal : ∀ i, Guest m (x i) (context i)

namespace Patch
variable (u : Patch P m)
def extent : B := ⨆ i, u.mask i
def name : N := mix u.mask (fun i => pair (u.x i).vertices (u.x i).edges)
theorem name_eq (i : u.I) : u.mask i ≤ beq u.name (pair (u.x i).vertices (u.x i).edges) :=
  mix_at _ _ u.apart i

def result (F : Family r J d) (z E : N) : B :=
  ⨆ i, u.mask i ⊓ answers m F (u.x i) z E

theorem result_mem (z E : N) : u.result F z E ≤ mem z F.domain :=
  iSup_le fun _ => inf_le_right.trans (answers_mem _ _)

theorem chooseResult {F : Family r J d} :
    ∃ z E, (⨆ i, u.mask i ⊓ available m F (u.x i)) ≤ u.result F z E := by
  obtain ⟨z,E,he⟩ := selectTwo (u.result F) (by
    intro x y z w a ha hx hy
    apply (le_inf ha (le_inf hx hy)).trans
    unfold result answers
    rw [iSup_inf_eq]
    refine iSup_le fun i => le_iSup_of_le i ?_
    rw [inf_iSup_eq,iSup_inf_eq]
    refine iSup_le fun v => le_inf (inf_le_left.trans inf_le_left) (le_iSup_of_le v ?_)
    exact le_inf (le_inf (inf_le_left.trans (inf_le_right.trans
      (inf_le_left.trans inf_le_left))) ((le_inf (inf_le_right.trans inf_le_left)
        (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))).trans
          (beq_trans _ _ _))) ((le_inf (inf_le_right.trans inf_le_right)
        (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans (beq_trans _ _ _)))
  refine ⟨z,E,le_trans ?_ he⟩
  apply iSup_le
  intro i
  unfold available
  rw [inf_iSup_eq]
  refine iSup_le fun v => le_iSup_of_le (F.idx.val v.i) (le_iSup_of_le v.E
    (le_iSup_of_le i (inf_le_inf le_rfl (le_iSup_of_le v ?_))))
  rw [beq_refl,beq_refl,inf_top_eq,inf_top_eq]

theorem maximal (h : Receives m F) : ∃ z E, d ⊓ u.extent ≤ u.result F z E := by
  obtain ⟨z,E,he⟩ := u.chooseResult (F := F)
  refine ⟨z,E,le_trans ?_ he⟩
  unfold extent
  rw [inf_iSup_eq]
  exact iSup_le fun i => le_iSup_of_le i (le_inf inf_le_right
    ((inf_le_inf le_rfl (u.sub i)).trans (h.area (u.legal i))))
end Patch
end MixedBV.Internal
end

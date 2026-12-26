import MBV.FilUsed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "I" => CardTail ρ k true

abbrev Copies (ρ k : Cardinal.{u}) (W : Type u) := Σ i : CardTail ρ k true, W × DeltaCount.Stage (entry i)
variable {W : Type u} {θ : Cardinal.{u}} {H : FirstHost P ρ k W}
open scoped Classical
namespace ListBook
local notation "S" => DeltaCount.Stage
local notation "U" => Copies ρ k W
variable (K : ∀ i : CardTail ρ k true, ListBook H θ i)

theorem node_inj : Function.Injective (@entry ρ k true) := by
  intro i j h
  exact Subtype.ext (Ordinal.ToType.mk.symm.injective (Subtype.ext (Cardinal.aleph.injective h)))

def stamp (i : I) (v : U) : W × Option (S (entry i)) :=
  (v.2.1, if h : v.1 = i then some (h ▸ v.2.2) else none)

theorem stamp_same (i : I) (x : W) (j : S (entry i)) :
    stamp i (⟨i,x,j⟩ : U) = (x,some j) := by simp [stamp]

theorem stamp_other {i l : I} (ne : l ≠ i) (x : W) (j : S (entry l)) :
    stamp i (⟨l,x,j⟩ : U) = (x,none) := by simp [stamp,ne]

def liveCopy (v : U) : B :=
  if H.node v.2.1 = v.1 then (K v.1).valid v.2.1 v.2.2 else ⊥

def asks (v w : U) : B :=
  if entry v.1 < entry w.1 then ⊤ else (K v.1).allow v.2.1 v.2.2 (stamp v.1 w)

def raw : BooleanSimpleGraph B U where
  bit v w := (liveCopy K v ⊓ liveCopy K w) ⊓ (asks K v w ⊓ asks K w v) ⊓ H.graph.bit v.2.1 w.2.1
  symm v w := by rw [inf_comm (liveCopy K v),inf_comm (asks K v w),H.graph.symm]
  loopless v := by rw [H.graph.loopless,inf_bot_eq]

theorem valid_of_live {v : U} (h : liveCopy K v ≠ ⊥) : H.node v.2.1 = v.1 := by
  by_contra n
  exact h (ite_eq_right n)

theorem live_of_raw {v w : U} (h : (raw K).bit v w ≠ ⊥) :
    H.node v.2.1 = v.1 ∧ H.node w.2.1 = w.1 := by
  constructor
  · exact valid_of_live K fun e => h (bot_unique
      ((inf_le_left.trans (inf_le_left.trans inf_le_left)).trans_eq e))
  exact valid_of_live K fun e => h (bot_unique
    ((inf_le_left.trans (inf_le_left.trans inf_le_right)).trans_eq e))

theorem reaches {v w : U} (h : (raw K).bit v w ≠ ⊥) (lt : entry v.1 < entry w.1) :
    entry w.1 ≤ H.val v.2.1 := by
  obtain ⟨a,b⟩ := live_of_raw K h
  apply le_of_not_gt
  intro hn
  have lo : H.lvl v.2.1 < H.lvl w.2.1 := by unfold FirstHost.lvl; rw [a,b]; exact lt
  have hi : H.val v.2.1 < H.lvl w.2.1 := by unfold FirstHost.lvl; rw [b]; exact hn
  exact h (bot_unique (inf_le_right.trans_eq (H.high _ _ lo hi)))

theorem local_rule {v : U} (lo : H.val v.2.1 < entry v.1) (w : U) :
    (raw K).bit v w ≤ (K v.1).allow v.2.1 v.2.2 (stamp v.1 w) := by
  by_cases e : (raw K).bit v w = ⊥
  · exact e.trans_le bot_le
  have le : (raw K).bit v w ≤ asks K v w :=
    inf_le_left.trans (inf_le_right.trans inf_le_left)
  exact le.trans_eq (ite_eq_right fun h => lo.not_ge (h.le.trans (reaches K e h)))

#print axioms raw
#print axioms reaches
#print axioms local_rule
end ListBook
end MixedBV
end

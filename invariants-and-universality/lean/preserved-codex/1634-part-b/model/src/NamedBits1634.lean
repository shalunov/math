import AllReals1634
import CodesBorel1634
import UniFSigma1633
import Mathlib.Data.Fin.VecNotation

/-! §16.3.4(b). The named Fσ predicate on each output bit supplies a
Borel test with four levels. Its edge weights may be arbitrary Boolean
values from the forcing extension. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Borel
open EastonBV EastonBV.Name
variable {B : Type} [CompleteBooleanAlgebra B]

def namedBits (F : Decoder B) : Prop :=
  ∀ n, ∃ W : Name B, sub W (IU1633.Names.space B (Fin 2)) = ⊤ ∧
    IU1633.Names.NamedFSigma (Fin 2) W ∧
    ∀ x y : RealName B, IU1633.Names.test W ![x,y] = F x y n

theorem namedBits_respects (F : Decoder B) (h : namedBits F) : respects F = ⊤ := by
  refine top_unique (le_iInf fun x => le_iInf fun x' => le_iInf fun y => le_iInf fun y' =>
    le_himp_iff.mpr (le_iInf fun n => ?_))
  obtain ⟨W,_,_,hW⟩ := h n
  let p := (⊤ : B) ⊓ (equal x x' ⊓ equal y y')
  have he : p ⊓ F x y n = p ⊓ F x' y' n := by
    rw [← hW, ← hW]
    apply IU1633.Names.test_ext
    refine Fin.forall_fin_two.mpr ?_
    exact ⟨fun k => local_same ((inf_le_right.trans inf_le_left).trans (iInf_le _ k)),
      fun k => local_same ((inf_le_right.trans inf_le_right).trans (iInf_le _ k))⟩
  exact le_inf (le_himp_iff.mpr (he.le.trans inf_le_right))
    (le_himp_iff.mpr (he.ge.trans inf_le_right))

namespace FSigmaCode
open IU1633 (Cylinder hit lit openValue)

private abbrev Literal := Fin 2 × ℕ × Bool
private abbrev Cyl := Cylinder (Fin 2)
private abbrev Branch := ℕ ⊕ Cyl ⊕ Literal
private abbrev Node := Option Branch

private def node : ℕ → Node
  | 0 => none
  | n+1 => some ((exists_surjective_nat Branch).choose n)

private theorem onto : Function.Surjective node := by
  rintro (_ | b)
  · exact ⟨0,rfl⟩
  · obtain ⟨n,hn⟩ := (exists_surjective_nat Branch).choose_spec b
    exact ⟨n+1, congrArg some hn⟩

private def rank : Node → ℕ
  | none => 3
  | some (.inl _) => 2
  | some (.inr (.inl _)) => 1
  | some (.inr (.inr _)) => 0

private def input (i : Fin 2) : Node → ℕ → B
  | some (.inr (.inr a)), n => if i = a.1 ∧ n = a.2.1 then ⊤ else ⊥
  | _, _ => ⊥

private def pos : Node → Node → B
  | some (.inr (.inl c)), some (.inr (.inr a)) =>
    if a ∈ c ∧ a.2.2 = false then ⊤ else ⊥
  | _, _ => ⊥

variable (w : ℕ → Cyl → B)

private def neg : Node → Node → B
  | none, some (.inl _) => ⊤
  | some (.inl m), some (.inr (.inl c)) => w m c
  | some (.inr (.inl c)), some (.inr (.inr a)) =>
    if a ∈ c ∧ a.2.2 = true then ⊤ else ⊥
  | _, _ => ⊥

private def code : Code B where
  left i := input 0 (node i)
  right i := input 1 (node i)
  pos i j := pos (node i) (node j)
  neg i j := neg w (node i) (node j)

private theorem edge_bot (i j : Node) (h : ¬rank j < rank i) :
    pos i j ⊔ neg w i j = ⊥ := by
  rcases i with _ | (_ | (_ | _)) <;> rcases j with _ | (_ | (_ | _)) <;>
    simp [rank,pos,neg] at h ⊢

private theorem wf : (⊤ : B) ≤ (code w).wf := by
  refine le_iInf fun s => le_himp_iff.mpr (le_iInf fun i => ?_)
  let p := (⊤ : B) ⊓ ⨅ k, (⨅ j, (code w).edge k j ⇨ s j) ⇨ s k
  change p ≤ s i
  induction i using (measure (fun k => rank (node k))).wf.induction with
  | h i ih =>
    have hi : p ≤ (⨅ j, (code w).edge i j ⇨ s j) ⇨ s i :=
      inf_le_right.trans (iInf_le _ i)
    refine (le_inf le_rfl (le_iInf fun j => le_himp_iff.mpr ?_)).trans (le_himp_iff.mp hi)
    by_cases hj : rank (node j) < rank (node i)
    · exact inf_le_left.trans (ih j hj)
    · exact inf_le_right.trans ((edge_bot w _ _ hj).le.trans bot_le)

variable (x y : RealName B)

private def value : Node → B
  | none => ⨆ m, (openValue (w m) ![x,y])ᶜ
  | some (.inl m) => openValue (w m) ![x,y]
  | some (.inr (.inl c)) => (hit c ![x,y])ᶜ
  | some (.inr (.inr a)) => ![x,y] a.1 a.2.1

private theorem inputs (k : ℕ) (t : Bool) (i : Fin 2) :
    let z : Node := some (.inr (.inr (i,k,t)))
    (⨆ n, input 0 z n ⊓ x n) ⊔ (⨆ n, input 1 z n ⊓ y n) = ![x,y] i k := by
  revert i
  refine Fin.forall_fin_two.mpr ?_
  have pick (r : RealName B) : (⨆ n, (if n = k then ⊤ else ⊥) ⊓ r n) = r k := by
    refine le_antisymm (iSup_le fun n => ?_) (le_iSup_of_le k (by simp))
    split <;> simp_all
  constructor <;> simp [input,pick]

private theorem step (i : ℕ) :
    value w x y (node i) =
      (code w).step x y (fun j => value w x y (node j)) i := by
  unfold Code.step
  simp only [code]
  rw [onto.iSup_comp (fun z => (pos (node i) z ⊓ value w x y z) ⊔
    (neg w (node i) z ⊓ (value w x y z)ᶜ))]
  rcases node i with _ | (m | (c | ⟨a,k,t⟩))
  · simp [input,neg,pos,value,iSup_option,iSup_sum]
  · simp [input,neg,pos,value,iSup_option,iSup_sum,openValue]
  · simp only [value,input,bot_inf_eq,iSup_bot,bot_sup_eq,iSup_option,iSup_sum,
      neg,pos,sup_bot_eq,hit,compl_iInf,iSup_subtype]
    apply iSup_congr
    rintro ⟨a,k,t⟩
    by_cases h : (a,k,t) ∈ c
    · rw [iSup_pos h]
      cases t <;> simp [h,lit]
    · rw [iSup_neg h]
      simp [h]
  · rw [inputs x y k t a]
    simp [neg,pos,value]

theorem fsigma_borel (T : IU1633.Test B (Fin 2)) (h : IU1633.FSigma T) :
    bitTest (fun x y => T ![x,y]) = ⊤ := by
  obtain ⟨w,hw⟩ := h
  let v : Values B := fun x y i => value w x y (node i)
  refine top_unique (le_iSup_of_le (code w) (le_iSup_of_le v
    (le_inf (wf w) (le_iInf fun x => le_iInf fun y => le_inf ?_ (le_iInf fun i => ?_)))))
  · have he : T ![x,y] = v x y 0 := hw _
    simp [he,same]
  · have he : v x y i = (code w).step x y (v x y) i := step w x y i
    rw [← he]
    simp [same]

end FSigmaCode

theorem namedBits_borel (F : Decoder B) (h : namedBits F) :
    ∀ n, bitTest (fun x y => F x y n) = ⊤ := by
  intro n
  obtain ⟨W,_,hw,he⟩ := h n
  simp_rw [← he]
  exact FSigmaCode.fsigma_borel _ ((IU1633.Names.fsigma_iff _ W).mpr hw)

end IU1634.Borel
#print axioms IU1634.Borel.namedBits_respects
#print axioms IU1634.Borel.namedBits_borel

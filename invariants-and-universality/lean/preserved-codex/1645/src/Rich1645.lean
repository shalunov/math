import Mathlib.Data.Fintype.Sum
import Bridge1645
import GeneratedPool1645

/-! An ordinal palette receiving every diagram of length at most ℵ₁.
Use the sequence coding in the extension on arbitrary named values. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Set Cardinal IU1631 IU1632 History
open scoped Classical
universe u
variable {B X I : Type u} [CompleteBooleanAlgebra B] {a κ : Cardinal.{u}}

theorem sequenceBound (count : #(Val B κ) = κ) (seq : SequenceCoding B κ) :
    κ ^ ℵ₀ = κ := by
  obtain ⟨E,hE⟩ := seq
  have hi : Function.Injective E := by
    intro x y he
    have h := (hE ⊤ x y).mp (by rw [he,Index.agree_self])
    exact funext fun n => (agree_eq_top_iff _ _).mp (top_unique (h n))
  have h := mk_le_of_injective hi
  rw [mk_arrow,lift_id,lift_id,mk_ord_toType,count] at h
  exact le_antisymm h (self_le_power _ one_lt_aleph0.le)

abbrev World (B : Type u) [CompleteBooleanAlgebra B] (a κ : Cardinal.{u}) (X : Type u) :=
  (Label a κ → X) × Ultra B

namespace Rich
variable [Group X] [Finite I]
abbrev Rel := ULift.{u} (Fin 4)
abbrev Args (I : Type u) := I ⊕ ULift.{u} (Fin 3)

def rules (F : (I → X) → X) (r : Rel.{u}) (z : Args I → X) : Prop :=
  let x := z (.inr ⟨0⟩)
  let y := z (.inr ⟨1⟩)
  let t := z (.inr ⟨2⟩)
  match r.down with
  | 0 => x = y
  | 1 => x = 1
  | 2 => x = y * t
  | 3 => x = F fun j => z (.inl j)

def triple (i j k : Color a) : Args I → Color a :=
  Sum.elim (fun _ => i) (fun t => if t.down = 0 then i else if t.down = 1 then j else k)

theorem exists_palette (F : (I → X) → X)
    (ha : ℵ₀ ≤ a) (hak : a ≤ κ) (h : a ≤ ℵ₁) (hs : #B ≤ κ)
    (count : #(Val B κ) = κ) (seq : SequenceCoding B κ) :
    ∃ c : Palette B (World B a κ X) X κ, Rich c a F := by
  let _ := Fintype.ofFinite I
  have hk := ha.trans hak
  obtain ⟨e,he⟩ := Eval.stone B
  obtain ⟨tags⟩ := available (rules F) e ha h hk (sequenceBound count seq) hs
  obtain ⟨v,hv⟩ := realize tags
  obtain ⟨w,hw,hr⟩ := v.sections
  have size : #(Label a κ) ≤ κ := by
    rw [mk_prod,lift_id,lift_id,mk_ord_toType,mk_ord_toType]
    exact (mul_le_mul' hak le_rfl).trans_eq (mul_eq_self hk)
  let g (j : Label a κ) (d : World B a κ X) := d.1 j
  obtain ⟨rep,hg,one,inv,mul,op⟩ := generatedPool hk size g F
  let c : Palette B (World B a κ X) X κ := ⟨w,Prod.snd,hr,rep,zeroColor hk⟩
  refine ⟨c,c.closedOf one inv mul,op,fun x => ?_⟩
  let y i := g (tags.tag x i)
  have sat (r : Rel.{u}) (i : Args I → Color a) :
      w.run {d | rules F r (fun j => y (i j) d)} =
        e.run {U | rules F r (fun j => x U (i j))} :=
    (hw _).trans (atom_eq tags hv x r i)
  refine ⟨y,fun i => ?_,?_,?_,?_,?_⟩
  · obtain ⟨j,hj⟩ := hg (tags.tag x i)
    unfold y; rw [hj]; exact c.hasRep j
  · intro p i j hq
    exact (sat ⟨0⟩ (triple i j j)).trans ((congrArg e.run (Set.ext fun U => (hq U).symm)).trans (he p))
  · intro p i hq
    exact (he p).ge.trans ((e.mono hq).trans_eq (sat ⟨1⟩ (triple i i i)).symm)
  · intro p i j k hq
    exact (he p).ge.trans ((e.mono hq).trans_eq (sat ⟨2⟩ (triple i j k)).symm)
  · intro p i u hq
    exact (he p).ge.trans ((e.mono hq).trans_eq (sat ⟨3⟩ (Sum.elim u fun _ => i)).symm)

end Rich
end IU1645
end
#print axioms IU1645.sequenceBound
#print axioms IU1645.Rich.exists_palette

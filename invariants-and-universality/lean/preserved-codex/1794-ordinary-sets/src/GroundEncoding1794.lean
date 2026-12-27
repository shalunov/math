import PairValuation1794

/-! Expand every Boolean weight into actual conditions below it. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I P : Type u} [CompleteBooleanAlgebra B] [Preorder P] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

variable (e : Presentation P B)

abbrev Entry (a : Name B) := {s : a.idx × P // e.image s.2 ≤ a.weight s.1}

def encode : Name B → PSet.{u}
  | .sup I f w => .mk {s : I × P // e.image s.2 ≤ w s.1}
      fun s => groundPair (encode (f s.val.1)) (Raw.label s.val.2)

structure Coding (M : Hull.{u}) : Prop where
  label : ∀ p : P, Has M p → Own M (Raw.label p)
  listed : ∀ a : Name B, Own M a → Own M (encode e a)
  trace : ∀ a : Name B, Own M a → ∀ s : Entry e a,
    Has M s ↔ Has M s.val.1 ∧ Has M s.val.2

theorem coding : ∀ᶠ M in club, Coding e M := by
  have h : ∀ᶠ M in club, ∀ a : Name B, Own M a → ∀ i : a.idx, Has M i →
      ∀ p : P, Has M p → ∀ hp : e.image p ≤ a.weight i, Has M (⟨(i,p),hp⟩ : Entry e a) := by
    apply diagonal
    intro a
    apply diagonalS
    intro i
    apply diagonalS
    intro p
    by_cases hp : e.image p ≤ a.weight i
    · exact (has (⟨(i,p),hp⟩ : Entry e a)).mono fun _ hs _ => hs
    · exact Eventually.of_forall fun _ he => (hp he).elim
  filter_upwards [diagonalS fun p : P => own (Raw.label p),
    diagonal fun a => own (encode e a), diagonal fun a => diagonalS fun s : Entry e a =>
    (has s.val.1).and (has s.val.2),h] with M hl he hf hg
  exact ⟨hl,he,fun a ha s => ⟨hf a ha s,fun hs => hg a ha _ hs.1 _ hs.2 s.property⟩⟩

namespace Chart
variable {e} {H : FilterOn M P} {m : Interpretation G κ θ} (c : Chart e H m) (d : Coding e M)
include c d

theorem key_inj {p q : P} (hp : Has M p) (hq : Has M q) (h : (key M p).Equiv (key M q)) :
    p = q := Raw.label_inj p q ((c.oldEq (d.label _ hp) (d.label _ hq)).mp h)

theorem code_mem {a : Name B} (ha : Own M a) (z : SetObj.{u}) :
    z ∈ old M (encode e a) ↔ ∃ i : a.idx, Has M i ∧ ∃ p : P, Has M p ∧
      e.image p ≤ a.weight i ∧ z.Equiv (groundPair (old M (encode e (a.item i))) (key M p)) := by
  cases a with
  | sup I f w =>
    rw [old_mem,encode]
    constructor
    · rintro ⟨s,hs,ez⟩
      obtain ⟨hi,hp⟩ := (d.trace _ ha s).mp hs
      exact ⟨_,hi,_,hp,s.property,ez.trans
        (c.oldPair (d.listed _ (c.cl.item _ ha _ hi)) (d.label _ hp))⟩
    · rintro ⟨i,hi,p,hp,hw,ez⟩
      exact ⟨⟨(i,p),hw⟩,(d.trace _ ha ⟨(i,p),hw⟩).mpr ⟨hi,hp⟩,
        ez.trans (c.oldPair (d.listed _ (c.cl.item _ ha _ hi)) (d.label _ hp)).symm⟩

theorem hereditary {a : Name B} (ha : Own M a) : Hereditary M P (old M (encode e a)) := by
  let S : Set SetObj.{u} := {x | ∃ b : Name B, Own M b ∧ x = old M (encode e b)}
  refine ⟨S,⟨_,⟨a,ha,rfl⟩,.refl _⟩,?_⟩
  rintro _ ⟨b,hb,rfl⟩ z hz
  obtain ⟨i,hi,p,hp,_,ez⟩ := (c.code_mem d hb z).mp hz
  exact ⟨_,⟨_,c.cl.item _ hb _ hi,rfl⟩,p,hp,ez⟩

theorem val_encode {a : Name B} (ha : Own M a) :
    (val H (old M (encode e a))).Equiv (eval e H a) := by
  induction a with
  | sup I f w ih =>
    apply PSet.Mem.ext
    intro z
    rw [val_mem,eval_mem]
    constructor
    · rintro ⟨b,p,hbp,hp,ez⟩
      obtain ⟨i,hi,q,hq,hw,ep⟩ := (c.code_mem d ha _).mp hbp
      obtain ⟨eb,eq⟩ := groundPair_inj ep
      have he := c.key_inj d (H.inside _ hp) hq eq
      subst q
      exact ⟨i,hi,⟨_,hp,hw⟩,(ez.trans (val_congr H eb)).trans (ih i (c.cl.item _ ha _ hi))⟩
    · rintro ⟨i,hi,⟨p,hp,hw⟩,ez⟩
      exact ⟨_,p,(c.code_mem d ha _).mpr ⟨i,hi,p,H.inside _ hp,hw,.refl _⟩,hp,
        ez.trans (ih i (c.cl.item _ ha _ hi)).symm⟩

theorem eval_in {a : Name B} (ha : Own M a) : eval e H a ∈ extension H :=
  (extension_mem _ _).mpr ⟨_,(base_mem _).mpr ⟨_,d.listed _ ha,.refl _⟩,c.hereditary d ha,
    (c.val_encode d ha).symm⟩

theorem base_in : base M ⊆ extension H := by
  apply PSet.subset_iff.mpr
  intro z hz
  obtain ⟨a,ha,eq⟩ := (base_mem _).mp hz
  rw [← eval_check e H] at eq
  exact (PSet.Mem.congr_left eq).mpr (c.eval_in d (c.cl.checkOwn _ ha))

end Chart
end IU1794.Extension.Internal.Ordinary
end

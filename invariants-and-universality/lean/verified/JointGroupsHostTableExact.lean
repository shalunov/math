module
public import JointGroupsBoundedCodeExact

@[expose] public section
open scoped Cardinal Classical commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def CoherentScalars.zero (p : ℕ) (hp : p ≠ 0) : CoherentScalars p :=
  ⟨fun _ => 0,fun _ => pow_pos (Nat.pos_of_ne_zero hp) _,fun _ _ _ => Nat.zero_mod _⟩

theorem CoherentScalars.extensionality {p : ℕ} {r s : CoherentScalars p}
    (h : ∀ n, r.residue n = s.residue n) : r = s := by
  cases r
  cases s
  congr
  exact funext h

variable {p : ℕ} {H : Type u} [Group H]

def MarksSeries (u v w : H) (c : CoherentScalars p) : Prop :=
  ∀ n : ℕ, RatioAt (p^n) (c.residue n) u v w

/-- Choice of the consistent value, when it exists, as a set-theoretic
label in the host table; otherwise use its fixed zero label. -/
def label (hp : p ≠ 0) (u v w : H) : CoherentScalars p :=
  if h : ∃ c : CoherentScalars p, MarksSeries u v w c then h.choose else CoherentScalars.zero p hp

theorem label_eq (hp : p ≠ 0) (hc : ClassTwo H) {u v w : H} {c : CoherentScalars p}
    (he : MarksSeries u v w c) : label hp u v w = c := by
  have hh : ∃ d : CoherentScalars p, MarksSeries u v w d := ⟨c,he⟩
  unfold label
  rw [dite_eq_left hh]
  apply CoherentScalars.extensionality
  intro n
  exact RatioAt.residue_unique hc (hh.choose.bounded n) (c.bounded n) (hh.choose_spec n) (he n)

section RectangularCodes
variable {W : Type u} {b : Cardinal.{u}} (h : Cardinal.mk W ≤ b)

def axisEmbedding : W ↪ b.ord.ToType :=
  Classical.choice ((Cardinal.le_def _ _).mp (h.trans_eq (Cardinal.mk_ord_toType b).symm))

def axisEquiv : W ≃ Set.range (axisEmbedding h) :=
  Equiv.ofInjective (axisEmbedding h) (axisEmbedding h).injective
end RectangularCodes

theorem group_col_size {b : Cardinal.{u}} (H : BoundedGroup b) (hb : ℵ₀ ≤ b) :
    Cardinal.mk (H.verts × H.verts) ≤ b := by
  have hV : Cardinal.mk H.verts ≤ b := (Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType b)
  rw [Cardinal.mk_prod,Cardinal.lift_id]
  exact (mul_le_mul' hV hV).trans_eq (Cardinal.mul_eq_self hb)

def hostRow {b : Cardinal.{u}} (H : BoundedGroup b) : H.verts ≃
    Set.range (axisEmbedding ((Cardinal.mk_subtype_le H.verts).trans_eq (Cardinal.mk_ord_toType b))) :=
  axisEquiv ((Cardinal.mk_subtype_le H.verts).trans_eq (Cardinal.mk_ord_toType b))

def hostCol {b : Cardinal.{u}} (H : BoundedGroup b) (hb : ℵ₀ ≤ b) : H.verts × H.verts ≃
    Set.range (axisEmbedding (group_col_size H hb)) :=
  axisEquiv (group_col_size H hb)

def hostTable {b : Cardinal.{u}} (H : BoundedGroup b) (hb : ℵ₀ ≤ b) (hp : p ≠ 0) :
    TableCode (ULift.{u} (CoherentScalars p)) b :=
  letI := H.group
  ⟨_,_,fun i j => ⟨label hp ((hostRow H).symm i) ((hostCol H hb).symm j).1 ((hostCol H hb).symm j).2⟩⟩

theorem hostTable_read {b : Cardinal.{u}} (H : ClassTwoCode b) (hb : ℵ₀ ≤ b) (hp : p ≠ 0)
    (u : H.val.verts) (v w : H.val.verts) (c : CoherentScalars p)
    (h : letI := H.val.group; MarksSeries u v w c) :
    (hostTable H.val hb hp).val (hostRow H.val u) (hostCol H.val hb (v,w)) = ULift.up c := by
  apply ULift.ext
  let : Group H.val.verts := H.val.group
  change label hp ((hostRow H.val).symm (hostRow H.val u)) _ _ = c
  rw [Equiv.symm_apply_apply]
  have hw := (hostCol H.val hb).symm_apply_apply (v,w)
  change label hp u ((hostCol H.val hb).symm (hostCol H.val hb (v,w))).1
      ((hostCol H.val hb).symm (hostCol H.val hb (v,w))).2 = c
  rw [hw]
  exact label_eq hp H.property h

#print axioms hostTable_read
end
end IU.Root.Ch17.JointGroups

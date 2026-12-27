import IU1077JReflection
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Only actual coloured edges. A fixed point of the extended bank
permutation supplies no bank edge. -/
def RawBank (i j : D.Occ) : Prop := D.Stroke .raw i j ∨ D.Stroke .bank i j

theorem rawBank_iff (i j : D.Occ) :
    D.RawBank i j ↔ D.rawMate i = j ∨ D.bankMate i = some j := by
  rw [RawBank,D.rawMate_eq,D.bank_some]
  rfl

theorem rawBank_irrefl (i : D.Occ) : ¬ D.RawBank i i := by
  rw [D.rawBank_iff]
  rintro (h|h)
  · exact (D.rawMate_read i).2.2.2.2 h
  exact (D.bank_partial i i h).1 rfl

theorem rawBank_raw (i : D.Occ) : Relation.EqvGen D.RawBank i (D.rawMate i) :=
  .rel _ _ (.inl (D.rawMate_read i).1)

theorem rawBank_B (i : D.Occ) : Relation.EqvGen D.RawBank i (D.B i) := by
  cases h : D.bankMate i with
  | none => rw [(D.B_fixed i).mpr h]; exact .refl _
  | some j =>
    rw [(D.B_some h).1]
    exact .rel _ _ ((D.rawBank_iff i j).mpr (.inr h))

theorem rawBank_J (i : D.Occ) : Relation.EqvGen D.RawBank i (D.J i) :=
  .trans _ _ _ (D.rawBank_raw i) (D.rawBank_B (D.rawMate i))

theorem rawBank_pow (i : D.Occ) (n : ℕ) :
    Relation.EqvGen D.RawBank i ((D.J ^ n) i) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact .trans _ _ _ ih (D.rawBank_J _)

theorem cycle_rawBank {i j : D.Occ} (h : D.J.SameCycle i j) :
    Relation.EqvGen D.RawBank i j := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  exact D.rawBank_pow i n

/-- A single edge, of either colour, lands on the reflected cycle. -/
theorem rawBank_edge {i j : D.Occ} (h : D.RawBank i j) : D.J.SameCycle (D.rawMate i) j := by
  rcases (D.rawBank_iff i j).mp h with e|e
  · exact e.sameCycle _
  have hb := (D.B_some e).1
  rw [← hb,← D.J_raw]
  exact (Equiv.Perm.SameCycle.refl D.J _).apply_right

theorem rawBank_cycles {i j : D.Occ} (h : Relation.EqvGen D.RawBank i j) :
    D.J.SameCycle i j ∨ D.J.SameCycle (D.rawMate i) j := by
  induction h with
  | rel _ _ e => exact .inr (D.rawBank_edge e)
  | refl => exact .inl .rfl
  | symm _ _ _ ih =>
    rcases ih with e|e
    · exact .inl e.symm
    exact .inr ((D.raw_cycle_swap _ _).mpr e.symm)
  | trans _ _ _ _ _ ih ik =>
    rcases ih with e|e <;> rcases ik with g|g
    · exact .inl (e.trans g)
    · exact .inr ((D.raw_cycle e).trans g)
    · exact .inr (e.trans g)
    exact .inl (((D.raw_cycle_swap _ _).mp e).trans g)

theorem rawBank_iff_cycles (i j : D.Occ) :
    Relation.EqvGen D.RawBank i j ↔
      D.J.SameCycle i j ∨ D.J.SameCycle (D.rawMate i) j := by
  refine ⟨D.rawBank_cycles,?_⟩
  rintro (h|h)
  · exact D.cycle_rawBank h
  exact .trans _ _ _ (D.rawBank_raw i) (D.cycle_rawBank h)

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern

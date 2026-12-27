import ADClock

/-! A local code, even knowing its target cell and seeing the entire input
row, must miss a missing rank outside the signed jitter bound. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Descent
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
variable {n : ℕ} {a : Angle} {s : Pos} (B : Channel.Bank n a s)

abbrev Pairing := B.Time → B.Cell → B.Time → Prop

def Score (j : B.Out) (c : B.Cell) (k : B.Cell → B.Out) (i : B.Ix) (P : Pairing B) :=
  ∃ (l f : ℕ) (d : Fin f → B.Cell) (rev : Fin f → Bool) (E : Finset (Tick B l))
    (cell : E → Fin f) (target : E → Tick B l)
    (guess : Fin f → Fin l → Fin s.val → Fin (radix n)),
    f * 2 * (radix n ^ digits B.ranks * l) < E.card * radix n ∧
    (∀ x y : E, cell x = cell y →
      Mixed.Close (rev (cell x))
        (Mixed.place (radix n) l (coord B (k (d (cell x))) (d (cell x)) i))
        x.val.val y.val.val (target x).val (target y).val) ∧
    ∀ x : E,
      P (atTick B x.val) (d (cell x)) (atTick B (target x)) ∧
      B.axis (k (d (cell x))) (d (cell x)) i (atTick B (target x)) =
        guess (cell x) x.val.modNat (B.atom j c (atTick B x.val))

theorem recover_rank {j : B.Out} {c : B.Cell} {k : B.Cell → B.Out} {i : B.Ix}
    {P : Pairing B} (h : Score B j c k i P) :
    ∃ x d y, P x d y ∧ B.idAt j c i = B.idAt (k d) d i := by
  obtain ⟨l,f,d,rev,E,cell,target,guess,large,near,hit⟩ := h
  let flip (u : Fin f) := B.flipAt i (B.select (k (d u)) (d u) i)
  let predict (u : Fin f) (z : Fin l × (B.Ix → Fin (radix n))) :=
    (toggle (flip u)).symm (guess u z.1 (unpackRow B j c z.2))
  let dst (u : Fin f) := coord B (k (d u)) (d u) i
  have hp (x : E) :
      Mixed.pattern (dst (cell x)) (target x) =
        predict (cell x) (Mixed.observe (coord B j c) x.val) := by
    apply (toggle (flip (cell x))).injective
    rw [show predict (cell x) (Mixed.observe (coord B j c) x.val) =
      (toggle (flip (cell x))).symm (guess (cell x) x.val.modNat
        (unpackRow B j c (Mixed.observe (coord B j c) x.val).2)) from rfl,
      apply_symm_apply,unpackRow_read,← (hit x).2,coordinate_read]
  by_contra hn
  have hb : ∀ x : E, ∀ u, coord B j c u ≠ dst (cell x) := by
    intro x u he
    have hh := coord_eq B he
    have hui : u = i := (B.id_fields hh).1
    subst u
    exact hn ⟨_,_,_,(hit x).1,hh⟩
  have hh := Mixed.hit_bound (radix_even n) (coord B j c) dst rev E cell target
    predict near hp hb
  rw [Fintype.card_fin] at hh
  exact Nat.not_le_of_gt large hh

theorem all_hits {j : B.Out} {c d : B.Cell} {k : B.Cell → B.Out} {i : B.Ix}
    {P : Pairing B} (h : ∀ x, P x d x.rev)
    (agree : ∀ x, B.axis (k d) d i x.rev = B.axis j c i x) :
    Score B j c k i P := by
  refine ⟨1,1,fun _ => d,fun _ => true,Finset.univ,fun _ => 0,fun x => x.val.rev,
    fun _ _ v => (split (prior n) (B.F.oldCode v i)).2,?_,?_,?_⟩
  · rw [Finset.card_univ,Fintype.card_fin,mul_comm _ (radix n)]
    exact Nat.mul_lt_mul_of_pos_right (by have := big n; omega) B.Lpos
  · intro x y _
    have hp : 0 < Mixed.place (radix n) 1 (coord B (k d) d i) :=
      Nat.mul_pos Nat.one_pos (Nat.pow_pos (by have := big n; omega))
    change x.val.rev.val + x.val.val < y.val.rev.val + y.val.val +
        Mixed.place (radix n) 1 (coord B (k d) d i) ∧
      y.val.rev.val + y.val.val < x.val.rev.val + x.val.val +
        Mixed.place (radix n) 1 (coord B (k d) d i)
    rw [Fin.val_rev,Fin.val_rev]
    omega
  · intro x
    have ht : atTick B (l:=1) x.val = x.val := atTick_one B x.val
    have hr : atTick B (l:=1) x.val.rev = x.val.rev := atTick_one B x.val.rev
    refine ⟨?_,?_⟩
    · rw [ht,hr]
      exact h _
    · rw [ht,hr]
      exact (agree x.val).trans (congrArg Prod.snd (B.field j c x.val i)).symm

end ToralAbC.Nested.Descent

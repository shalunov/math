import Mux

open InvariantsUniversality.LeastSupports.GoodPrefix
namespace RMatching.Converse
noncomputable section

abbrev D := Quotient degrees

def native : D → TuringDegree := Quotient.map bits (fun _ _ h => h)

scoped instance orderD : PartialOrder D := PartialOrder.lift native (by
  intro x y
  induction x, y using Quotient.inductionOn₂ with
  | _ x y =>
    intro h
    change toAntisymmetrization TuringReducible (bits x) =
      toAntisymmetrization TuringReducible (bits y) at h
    have e := Quotient.exact h
    exact Quotient.sound e)

theorem degree_le (x y : Tape) :
    degree x ≤ degree y ↔ Nat.RecursiveIn {bits y} (bits x) :=
  RecursiveIn.iff_nat

theorem pick {O : Set (ℕ →. ℕ)} {c : ℕ → Prop} [DecidablePred c]
    (hc : PrimrecPred c) {f g : ℕ → ℕ}
    (hf : Nat.RecursiveIn O (fun t => Part.some (f t)))
    (hg : Nat.RecursiveIn O (fun t => Part.some (g t))) :
    Nat.RecursiveIn O (fun t => Part.some (if c t then f t else g t)) := by
  have l : Primrec (fun t : ℕ => t.unpair.1) := Primrec.nat_iff.mpr .left
  have r : Primrec (fun t : ℕ => t.unpair.2) := Primrec.nat_iff.mpr .right
  have p := Primrec.ite (hc.comp l) (l.comp r) (r.comp r)
  have hi : Nat.RecursiveIn O (fun t => Part.some t) := Nat.Primrec.id.recursiveIn
  refine (((Primrec.nat_iff.mp p).recursiveIn).comp (hi.pair (hf.pair hg))).of_eq fun t => ?_
  simp [Seq.seq]

theorem pack_le {n : ℕ} (hn : 0 < n) (x : Fin n → Tape) (d : D) :
    degree (pack hn x) ≤ d ↔ ∀ i, degree (x i) ≤ d := by
  induction d using Quotient.inductionOn with
  | _ z =>
  change degree (pack hn x) ≤ degree z ↔ ∀ i, degree (x i) ≤ degree z
  simp only [degree_le]
  constructor
  · intro h i
    have p := Primrec.nat_add.comp (Primrec.const i.val) (Primrec.nat_mul.comp
      (Primrec.const n) (Primrec.id (α := ℕ)))
    refine (h.comp (Primrec.nat_iff.mp p).recursiveIn).of_eq fun t => ?_
    have hi : (⟨(i.val + n * t) % n, Nat.mod_lt _ hn⟩ : Fin n) = i :=
      Fin.ext ((Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt i.isLt))
    refine (Part.bind_some (i.val + n * t) (bits (pack hn x))).trans ?_
    simp only [bits, zero_add, pack, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt i.isLt, hi]
  · intro h
    let r : ℕ → Fin n := fun t => ⟨t % n, Nat.mod_lt _ hn⟩
    have aux (s : Finset (Fin n)) : Nat.RecursiveIn {bits z}
        (fun t => Part.some (if r t ∈ s then (x (r t) (t / n)).toNat else 0)) := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.notMem_empty, ite_false]
        exact (Primrec.nat_iff.mp (Primrec.const 0)).recursiveIn
      | @insert i s _ ih =>
        have hc : PrimrecPred (fun t => r t = i) :=
          (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const n))
            (Primrec.const i.val)).of_eq fun t => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        have hd := Primrec.nat_div.comp (Primrec.id (α := ℕ)) (Primrec.const n)
        have hr : Nat.RecursiveIn {bits z} (fun t => Part.some (x i (t / n)).toNat) :=
          ((h i).comp (Primrec.nat_iff.mp hd).recursiveIn).of_eq fun t =>
            Part.bind_some (t / n) (bits (x i))
        refine (pick hc hr ih).of_eq fun t => ?_
        by_cases ht : r t = i <;> simp [ht]
    exact (aux Finset.univ).of_eq fun t => by simp [bits, pack, r]

theorem inter_le (x y : Tape) (d : D) :
    degree (interleave x y) ≤ d ↔ degree x ≤ d ∧ degree y ≤ d := by
  let a : Fin 2 → Tape := fun i => if i.val = 0 then x else y
  have e : interleave x y = pack (by decide : 0 < 2) a := by
    funext t
    simp [interleave, pack, a, ite_apply]
  rw [e, pack_le]
  refine ⟨fun h => ⟨h 0, h 1⟩, fun h i => ?_⟩
  unfold a
  split
  exacts [h.1, h.2]

scoped instance supD : SemilatticeSup D where
  sup a b := degree (interleave a.out b.out)
  le_sup_left a b := by
    have h := ((inter_le a.out b.out _).mp le_rfl).1
    rwa [show degree a.out = a from a.out_eq] at h
  le_sup_right a b := by
    have h := ((inter_le a.out b.out _).mp le_rfl).2
    rwa [show degree b.out = b from b.out_eq] at h
  sup_le a b c ha hb := by
    apply (inter_le a.out b.out c).mpr
    rwa [show degree a.out = a from a.out_eq, show degree b.out = b from b.out_eq,
      and_iff_right ha]

theorem join_degree (x y : Tape) : degree (interleave x y) = degree x ⊔ degree y :=
  eq_of_forall_ge_iff fun d => (inter_le x y d).trans sup_le_iff.symm

end
end RMatching.Converse

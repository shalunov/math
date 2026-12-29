import RR.Fetch
import RR.Compiler
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open RR.Transport RR.Enum RR.Cube
open scoped Classical
namespace RR.Fetch
noncomputable section

theorem mask_read : ReadsNat (fun r i => flag (mask i ⊆ graph r)) := by
  let P (r : Tape) (i j : ℕ) := ¬ j ∈ mask i ∨ j.unpair.2 = tapeNat r j.unpair.1
  have a : ReadsNat (fun r k => flag (P r k.unpair.1 k.unpair.2)) := by
    have t : Check ∅ (fun v => ¬v.unpair.1.unpair.2 ∈ mask v.unpair.1.unpair.1 ∨
        v.unpair.1.unpair.2.unpair.2 = v.unpair.2) :=
      (bit (projL .left) (projR .left)).not.or
        (Check.eq (projR (projR .left)) .right)
    have o : ReadsNat (fun r => tapeNat r) := ⟨.oracle,fun _ _ => rfl⟩
    simpa only [P,Nat.unpair_pair] using (const_read t).comp
      ((const_read .id).pair (o.comp (const_read (projL .right))))
  have e (r : Tape) (i : ℕ) : (∀ j < i, P r i j) ↔ mask i ⊆ graph r :=
    ⟨fun u j l => (u j (mask_bound _ _ l)).resolve_left (not_not.mpr l),
      fun u j _ => or_iff_not_imp_left.mpr fun l => u (not_not.mp l)⟩
  simpa only [Nat.unpair_pair,e] using (bounded P a).comp (const_read (.pair .id .id))

theorem search {Q : Tape → ℕ → ℕ → Prop}
    (a : ReadsNat (fun r k => flag (¬ Q r k.unpair.1 k.unpair.2))) :
    ∃ e, Num e ∧ ∀ r i,
      ((∃ j, Q r i j) → ∃ d, Evaluates (tapeNat r) (exprAt (e i)) 0 d) ∧
      ∀ d, Evaluates (tapeNat r) (exprAt (e i)) 0 d → ∃ j : ℕ, Q r i j ∧ j.unpair.1 = d := by
  obtain ⟨c,u⟩ := a
  let g := Expr.comp .left (.mu c)
  refine ⟨specialize g,specialize_num g,fun r i => ?_⟩
  let p := fun j => (fun m : ℕ => decide (m=0)) <$> denote (tapeNat r) c (Nat.pair i j)
  have h (d : ℕ) : Evaluates (tapeNat r) (exprAt (specialize g i)) 0 d ↔
      ∃ j ∈ Nat.rfind p, j.unpair.1 = d := by
    rw [specialize,exprAt_index,evaluates_denote]
    simp only [denote,numeral_exact,Bind.bind]
    change d ∈ (Part.some i).bind (fun t => denote (tapeNat r) g t) ↔ _
    rw [Part.bind_some]
    change d ∈ (Nat.rfind p).bind (fun t => Part.some t.unpair.1) ↔ _
    simp only [Part.mem_bind_iff,Part.mem_some_iff,eq_comm]
  have w (j : ℕ) : true ∈ p j ↔ Q r i j := by simp [p,u,flag,Functor.map]
  constructor
  · rintro ⟨j,l⟩
    have b : (Nat.rfind p).Dom :=
      Nat.rfind_dom.mpr ⟨j,(w _).mpr l,fun {k} _ => by simp [p,u,Functor.map]⟩
    obtain ⟨k,v⟩ := Part.dom_iff_mem.mp b
    exact ⟨_,(h _).mpr ⟨k,v,rfl⟩⟩
  intro d hd
  obtain ⟨j,v,l⟩ := (h _).mp hd
  exact ⟨j,(w j).mp (Nat.rfind_spec v),l⟩

theorem program {P : Record → ℕ → Prop} (h : Test P) :
    ∃ e, Num e ∧ ∀ r i,
      ((∃ d, P (graph r) (Nat.pair i d)) → ∃ d, Evaluates (tapeNat r) (exprAt (e i)) 0 d) ∧
      ∀ d, Evaluates (tapeNat r) (exprAt (e i)) 0 d → P (graph r) (Nat.pair i d) := by
  obtain ⟨T,u,g⟩ := (listed_iff _).mpr h
  obtain ⟨B,v,w⟩ := u ∅
  let Q (r : Tape) (i j : ℕ) := B (Nat.pair j.unpair.2.unpair.1 (Nat.pair i j.unpair.1))
    j.unpair.2.unpair.2 ∧ mask j.unpair.2.unpair.1 ⊆ graph r
  have a : ReadsNat (fun r k => flag (¬ Q r k.unpair.1 k.unpair.2)) := by
    have q : Check ∅ (fun i => ¬(i.unpair.1 = 1 ∧ i.unpair.2 = 1)) :=
      ((Check.eq .left (.const 1)).and (Check.eq .right (.const 1))).not
    have b := v.reindex (.pair (.pair (projL (projR .right)) (.pair .left (projL .right)))
      (projR (projR .right)))
    have c := (const_read q).comp ((const_read b).pair
      (mask_read.comp (const_read (projL (projR .right)))))
    simpa [flag,Q] using c
  obtain ⟨e,t,hc⟩ := search a
  refine ⟨e,t,fun r i => ⟨?_,?_⟩⟩
  · rintro ⟨d,l⟩
    obtain ⟨m,n,z⟩ := (g (graph r) _).mp l
    obtain ⟨j,y⟩ := (w _).mp n
    exact (hc r i).1 ⟨Nat.pair d (Nat.pair m j),by simpa [Q] using And.intro y z⟩
  intro d l
  obtain ⟨j,⟨y,z⟩,rfl⟩ := (hc r i).2 d l
  exact (g (graph r) _).mpr ⟨_,(w _).mpr ⟨_,y⟩,z⟩
end
end RR.Fetch

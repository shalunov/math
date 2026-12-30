import SharpActualEMTailClosed

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {J : V.obj → Prop} {B x α β : V.obj}

/-- Substitute the unique name only in coordinates fixed at x on both
sides. A moving coordinate can still have value x on one side. -/
private theorem emNamedGoodOuter
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β)
    (name : ∃ φ : Formula, ∀ y, sharpLiteralConstructible V B y →
      (sharpClassSat V.mem (sharpLiteralConstructible V B)
        (push y (push α (push β (V.env B)))) φ ↔ y = x))
    (xc : sharpLiteralConstructible V B x) (ac : ∀ i, J i → V.mem α i) :
    goodAt V (sharpLiteralConstructible V B) J (fun z => z = x) := by
  classical
  obtain ⟨φ,defn⟩ := name
  intro i ji n s t ls lt u v change f
  let I := sharpLiteralConstructible V B
  let fixed (k : Nat) := u k = x ∧ v k = x
  let base (w : Nat → V.obj) :=
    push α (push β (push B (fun k => if fixed k then B else w k)))
  have varies' : ∀ k, varies V i (fun z => z = B) s t (base u k) (base v k) := by
    intro k
    rcases k with _|_|_|k
    · exact .inl ⟨rfl,.inr (ac _ ji)⟩
    · exact .inl ⟨rfl,.inr (tail.ord _ ji).2⟩
    · exact .inl ⟨rfl,.inl rfl⟩
    · change varies V i (fun z => z = B) s t (if fixed k then B else u k)
        (if fixed k then B else v k)
      by_cases h : fixed k
      · rw [ite_eq_left h,ite_eq_left h]
        exact .inl ⟨rfl,.inl rfl⟩
      rw [ite_eq_right h,ite_eq_right h]
      rcases change k with ⟨eq,ux|early⟩|move
      · exact (h ⟨ux,eq.symm.trans ux⟩).elim
      · exact .inl ⟨eq,.inr early⟩
      · exact .inr move
  let ρ := push 0 (push 1 (push 2 (fun _ => 3)))
  have read (w : Nat → V.obj) (y : V.obj) (yc : I y) :
      sharpClassSat V.mem I (push y (base w)) (sharpRename ρ φ) ↔ y = x := by
    have slots : push y (base w) ∘ ρ = push y (push α (push β (V.env B))) := by
      funext k
      rcases k with _|_|_|k <;> rfl
    rw [sharp_class_rename,slots]
    exact defn y yc
  have lift := sharp_actual_em_unique_type_extend V.mem I I (base u) (base v)
    (sharpRename ρ φ) x x (tail.good i ji n s t ls lt _ _ varies') xc xc
    ((read u _ xc).mpr rfl) ((read v _ xc).mpr rfl)
    (fun y yc => (read u y yc).mp) (fun y yc => (read v y yc).mp)
  let σ (k : Nat) := if fixed k then 0 else k+4
  have slots (w : Nat → V.obj) (hit : ∀ k, fixed k → w k = x) :
      push x (base w) ∘ σ = w := by
    funext k
    by_cases h : fixed k
    · simp only [Function.comp_apply,σ,ite_eq_left h]
      exact (hit k h).symm
    · simp only [Function.comp_apply,σ,ite_eq_right h]
      exact ite_eq_right h
  have same := lift (sharpRename σ f)
  rw [sharp_class_rename,sharp_class_rename,slots u (fun _ h => h.1),slots v (fun _ h => h.2)] at same
  exact same

/-- First fix the named parameter in the outer class, then relativize
every quantifier to the subclass defined there using that parameter. -/
theorem sharp_actual_em_named_good
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β)
    (name : ∃ φ : Formula, ∀ y, sharpLiteralConstructible V B y →
      (sharpClassSat V.mem (sharpLiteralConstructible V B)
        (push y (push α (push β (V.env B)))) φ ↔ y = x))
    (xc : sharpLiteralConstructible V B x) (ac : ∀ i, J i → V.mem α i)
    (classDef : ∃ ψ : Formula, ∀ z, sharpLiteralConstructible V B z →
      (sharpClassSat V.mem (sharpLiteralConstructible V B) (push z (V.env x)) ψ ↔
        sharpLiteralConstructible V x z))
    (sub : ∀ z, sharpLiteralConstructible V x z → sharpLiteralConstructible V B z) :
    goodAt V (sharpLiteralConstructible V x) J (fun z => z = x) := by
  obtain ⟨ψ,read⟩ := classDef
  have eq : insidePredicate V.mem (sharpLiteralConstructible V B) x ψ =
      sharpLiteralConstructible V x := by
    funext z
    exact propext ⟨fun ⟨zc,h⟩ => (read _ zc).mp h,
      fun hz => ⟨sub _ hz,(read _ (sub _ hz)).mpr hz⟩⟩
  rw [← eq]
  exact (emNamedGoodOuter tail name xc ac).inside (a := x) rfl ψ

end IU13B2.Dyadic.InternalTree.Loom

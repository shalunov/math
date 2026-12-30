import SharpActualEMClassSlotsEdges
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I : V.obj → Prop} {x y : V.obj} {P : (Nat → V.obj) → Prop}

/-- A formula naming x in slot zero, independently of the remaining
assignment. All variables are interpreted in the same class. -/
def emClassName (V : ZFCModel.{0}) (I : V.obj → Prop) (x : V.obj) : Prop :=
  I x ∧ emClassGD V I (fun s => s 0 = x)

theorem emClassGD.pull (d : emClassGD V I P) (ρ : Nat → Nat) :
    emClassGD V I (fun s => P (s ∘ ρ)) := by
  obtain ⟨p,read⟩ := d
  exact ⟨sharpRename ρ p,fun s hs => (sharp_class_rename _ _ _ _ _).trans
    (read _ (fun n => hs (ρ n)))⟩

theorem emClassName.slot (hx : emClassName V I x) (i : Nat) :
    emClassGD V I (fun s => s i = x) :=
  hx.2.pull (fun _ => i)

/-- Bind the named value once and redirect just its free coordinate
to that binder. All other free indices shift past the binder. -/
theorem emClassGD.bindName (d : emClassGD V I P) (j : Nat) (hx : emClassName V I x) :
    emClassGD V I (fun s => P (fun r => if r = j then x else s r)) := by
  let ρ := fun r : Nat => if r = j then 0 else r+1
  have e : emClassGD V I (fun s => ∃ z, I z ∧ z = x ∧ P (push z s ∘ ρ)) := by
    apply emClassGD.some
    have r := (hx.slot 0).both (d.pull ρ)
    apply r.congr
    intro s _
    have q : push (s 0) (fun k => s (k+1)) = s := by funext i; cases i <;> rfl
    rw [q]
  apply e.congr
  intro s _
  have q : push x s ∘ ρ = (fun r => if r = j then x else s r) := by
    funext r
    by_cases h : r = j <;> simp only [Function.comp_apply,ρ,h,ite_true,ite_false,push]
  rw [← q]
  exact ⟨fun ⟨_,_,h,p⟩ => h ▸ p,fun h => ⟨x,hx.1,rfl,h⟩⟩

private def emClassPrefix (v : Nat → V.obj) (k : Nat) (s : Nat → V.obj) :=
  push (s 0) (fun i => if i < k then v i else s (i+1))

private theorem emClassBindPrefix (v : Nat → V.obj) (hv : ∀ i, emClassName V I (v i))
    (d : emClassGD V I P) (k : Nat) : emClassGD V I (fun s => P (emClassPrefix v k s)) := by
  induction k with
  | zero =>
    apply d.congr
    intro s _
    have eq : emClassPrefix v 0 s = s := by
      funext i
      cases i <;> simp only [emClassPrefix,push,Nat.not_lt_zero,ite_false]
    rw [eq]
  | succ k ih =>
    apply (ih.bindName (k+1) (hv k)).congr
    intro s _
    have eq : emClassPrefix v k (fun r => if r = k+1 then v k else s r) =
        emClassPrefix v (k+1) s := by
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        change (if i < k then v i else if i+1 = k+1 then v k else s (i+1)) =
          if i < k+1 then v i else s (i+1)
        by_cases e : i = k
        · subst i
          simp
        by_cases h : i < k
        · rw [ite_eq_left h,ite_eq_left (Nat.lt_succ_of_lt h)]
        · rw [ite_eq_right h,ite_eq_right (by omega : i+1 ≠ k+1),ite_eq_right (by omega : ¬ i < k+1)]
    rw [eq]

/-- Eliminate every parameter of a literal formula by binding just
the finitely many names in its syntactic support. -/
theorem sharp_actual_em_class_eliminate (v : Nat → V.obj) (hv : ∀ i, emClassName V I (v i))
    (f : Formula) :
    emClassGD V I (fun s => sharpClassSat V.mem I (push (s 0) v) f) := by
  have d : emClassGD V I (fun s => sharpClassSat V.mem I s f) := ⟨f,fun _ _ => Iff.rfl⟩
  apply (emClassBindPrefix v hv d (sharpFreeBound f)).congr
  intro s _
  apply sharp_finite_free_vars
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    change (if i < sharpFreeBound f then v i else s (i+1)) = v i
    exact ite_eq_left (by omega)

theorem emClassName.ofMembership (tr : emClassTrans V I) (xi : I x)
    (d : emClassGD V I (fun s => V.mem (s 0) x)) : emClassName V I x := by
  refine ⟨xi,?_⟩
  have e : emClassGD V I (fun s => ∀ z, I z → (V.mem z (s 0) ↔ V.mem z x)) := by
    apply emClassGD.every
    exact (emClassGD.atom V I 0 1).iff d
  apply e.congr
  intro s hs
  exact ⟨fun r => V.laws.ext _ _ fun z => ⟨fun hz => (r _ (tr _ (hs _) _ hz)).mp hz,
    fun hz => (r _ (tr _ xi _ hz)).mpr hz⟩,fun h => by rw [h]; exact fun _ _ => Iff.rfl⟩

theorem emClassName.ofSlot (tr : emClassTrans V I) (xi : I x)
    (slot : emClassSlotDef V I (emClassName V I) x) : emClassName V I x := by
  obtain ⟨v,f,hv,read⟩ := slot
  exact emClassName.ofMembership tr xi ((sharp_actual_em_class_eliminate v hv f).congr
    (fun s hs => (read _ (hs 0)).symm))

end IU13B2.Dyadic.InternalTree.Loom

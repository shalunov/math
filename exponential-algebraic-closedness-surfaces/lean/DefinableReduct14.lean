module
public import ExactUnary14
@[expose] public section
noncomputable section
open FirstOrder FirstOrder.Language Set Function
namespace EAC.ResultI.Count.HP.Local.Real14
variable {M α β : Type} {L L' : Language.{0,0}} [L.Structure M] [L'.Structure M]
abbrev DFIn (L : Language.{0,0}) {M : Type} [L.Structure M] {α : Type} (f : (α→M)→M) :=
  (Set.univ : Set M).DefinableFun L f
abbrev DPIn (L : Language.{0,0}) {M : Type} [L.Structure M] {α : Type} (P : (α→M)→Prop) :=
  (Set.univ : Set M).Definable L {x | P x}
def FInterpret (L L' : Language.{0,0}) (M : Type) [L.Structure M] [L'.Structure M] :=
  ∀ {n : ℕ} (f : L.Functions n), DFIn L' (fun v : Fin n→M => Structure.funMap f v)

theorem translated_term (H : FInterpret L L' M) (t : L.Term β)
    {v : (α→M)→β→M} (V : ∀j, DFIn L' (fun x => v x j)) :
    DFIn L' (fun x => t.realize (v x)) := by
  induction t with
  | var j => exact V j
  | func f ts ih => exact (H f).comp ih

theorem reroute_coordinate {f : (β→M)→M} (h : DFIn L' f) (a : β→α) :
    DFIn L' (fun v => f (v ∘ a)) := by
  unfold DFIn Set.DefinableFun at *; exact h.preimage_comp (Option.map a)

theorem translated_bound (H : FInterpret L L' M) (no : ∀n,L.Relations n→False)
    {n : ℕ} (φ : L.BoundedFormula β n) {v : (α→M)→β→M} (V : ∀j,DFIn L' (fun x => v x j))
    {b : (α→M)→Fin n→M} (B : ∀j, DFIn L' (fun x => b x j)) :
    DPIn L' (fun x => φ.Realize (v x) (b x)) := by
  induction φ generalizing α with
  | falsum => exact Set.definable_empty
  | equal p q =>
    have h (j : _) : DFIn L' (fun x => Sum.elim (v x) (b x) j) := by
      cases j with | inl i => exact V i | inr i => exact B i
    exact (translated_term H p h).ofPred_eq (translated_term H q h)
  | rel f _ => exact (no _ f).elim
  | imp _ _ hp hq => exact (hp V B).himp (hq V B)
  | @all n φ ih =>
    let v' := fun (w : α⊕Unit→M) => v (w∘Sum.inl)
    let b' : ((α⊕Unit)→M)→Fin (n+1)→M := fun (w : α⊕Unit→M) => Fin.snoc (b (w∘Sum.inl)) (w (.inr ()))
    have hφ : DPIn L' (fun w => φ.Realize (v' w) (b' w)) := by
      apply ih (fun j => reroute_coordinate (V j) Sum.inl)
      intro j;cases j using Fin.lastCases with
      | last => simpa only [b',Fin.snoc_last] using (DefinableFun.proj (i := (Sum.inr () : α⊕Unit)) (L := L') (A := Set.univ))
      | cast i => simpa only [b',Fin.snoc_castSucc] using reroute_coordinate (B i) Sum.inl
    have h := hφ.forall_of_finite (α := α) (β := Unit)
    convert h using 1
    ext x
    change (∀t : M, φ.Realize (v x) (Fin.snoc (b x) t)) ↔ ∀z : Unit→M, φ.Realize (v x) (Fin.snoc (b x) (z ()))
    exact ⟨fun h z => h (z ()),fun h t => h (fun _ => t)⟩

theorem translate_set (H : FInterpret L L' M) (no : ∀n,L.Relations n→False)
    {S : Set (α→M)} (hS : (Set.univ : Set M).Definable L S) : (Set.univ : Set M).Definable L' S := by
  obtain ⟨φ,eq⟩ := Set.definable_iff_exists_formula_sum.mp hS
  rw [eq]
  apply translated_bound H no φ
  · intro j;cases j with
    | inl t => exact L'.definableFun_const α (mem_univ (t:M))
    | inr i => exact DefinableFun.proj L'
  exact fun i => i.elim0
end EAC.ResultI.Count.HP.Local.Real14
end

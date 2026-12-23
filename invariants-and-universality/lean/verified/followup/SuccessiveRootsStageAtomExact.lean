module
public import SuccessiveRootsMixedReadExact

@[expose] public section
universe u v
namespace InvariantsUniversality.SuccessiveRoots
open scoped Classical BigOperators
open InvariantsUniversality.Coordinates
noncomputable section

abbrev Atom (S : Type u) := S ⊕ Labels S
variable {S : Type u} [AddCommGroup S] {D : Type v} [AddCommGroup D]

def atomValue : Atom S → Stage S := Sum.elim (baseIn S) (freeOne S)

abbrev Part (a : Stage S) := Option {y : Labels S // y ∈ a.2.support}

def partAtom (a : Stage S) : Part a → Atom S
  | none => .inl a.1
  | some t => .inr t.val

def partCoeff (a : Stage S) : Part a → ℤ
  | none => 1
  | some t => a.2 t.val

theorem stage_expansion (a : Stage S) : (∑ t : Part a, partCoeff a t • atomValue (partAtom a t))=a := by
  classical
  rw [Fintype.sum_option]
  apply Prod.ext
  · simp [Prod.fst_sum,partAtom,partCoeff,atomValue,baseIn,freeOne]
  · rw [Prod.snd_add,Prod.snd_sum]
    change ((1:ℤ) • (0 : Free S)) + (∑ t : {y : Labels S // y ∈ a.2.support},
      a.2 t.val • Finsupp.single t.val (1:ℤ)) = a.2
    simp only [smul_zero,zero_add,Finsupp.smul_single, smul_eq_mul,mul_one]
    exact (Finset.sum_coe_sort a.2.support (fun i => Finsupp.single i (a.2 i))).trans (Finsupp.sum_single a.2)

theorem stages_expansion {j : ℕ} (f : Table (Stage S) j D) (a : Fin j → Stage S) :
    f a = ∑ x : (i : Fin j) → Part (a i),
      (∏ i, partCoeff (a i) (x i)) • f (fun i => atomValue (partAtom (a i) (x i))) := by
  classical
  conv_lhs => rw [show a = (fun i => ∑ x : Part (a i), partCoeff (a i) x • atomValue (partAtom (a i) x)) by
    funext i; exact (stage_expansion (a i)).symm]
  rw [f.map_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact f.map_smul_univ _ _

theorem stages_ext_atoms {j : ℕ} {f g : Table (Stage S) j D}
    (h : ∀ a : Fin j → Atom S, f (fun i => atomValue (a i)) = g (fun i => atomValue (a i))) : f=g := by
  ext a
  rw [stages_expansion f,stages_expansion g]
  exact Finset.sum_congr rfl (fun x _ => congrArg (_ • ·) (h _))

def Lawful {j : ℕ} (a : (Fin j → Atom S) → D) : Prop :=
  ∀ v p t w, a (Function.update v p (.inl (t+w))) =
    a (Function.update v p (.inl t)) + a (Function.update v p (.inl w))

theorem atoms_have_extension {j : ℕ} (a : (Fin j → Atom S) → D) (ha : Lawful a) :
    ∃ f : Table (Stage S) j D, ∀ v, f (fun i => atomValue (v i)) = a v := by
  classical
  induction j with
  | zero =>
    let x : Fin 0 → Atom S := Fin.elim0
    exact ⟨MultilinearMap.constOfIsEmpty ℤ (fun _ : Fin 0 => Stage S) (a x), fun v => congrArg a (Subsingleton.elim x v)⟩
  | succ j ih =>
    have law (t : Atom S) : Lawful (fun v => a (Fin.cons t v)) := by
      intro v p x y
      simpa only [Fin.cons_update] using ha (Fin.cons t v) p.succ x y
    let f (t : Atom S) := (ih (fun v => a (Fin.cons t v)) (law t)).choose
    have hf (t : Atom S) (v : Fin j → Atom S) :
        f t (fun i => atomValue (v i)) = a (Fin.cons t v) :=
      (ih (fun v => a (Fin.cons t v)) (law t)).choose_spec v
    let l : S →+ Table (Stage S) j D := AddMonoidHom.mk'
      (fun x => f (.inl x)) (fun t w => by
        apply stages_ext_atoms
        intro v
        change f (.inl (t+w)) _ = f (.inl t) _ + f (.inl w) _
        rw [hf,hf,hf]
        simpa only [Fin.update_cons_zero] using ha (Fin.cons (.inl t) v) 0 t w)
    let L : Stage S →+ Table (Stage S) j D := l.coprod (assemble (fun y => f (.inr y)))
    refine ⟨L.toIntLinearMap.uncurryLeft, fun v => ?_⟩
    have lok (t : Atom S) : L (atomValue t) = f t := by
      cases t with
      | inl x => simp [L,l,atomValue,baseIn]
      | inr y => simp [L,atomValue,freeOne]
    rw [LinearMap.uncurryLeft_apply]
    change L (atomValue (v 0)) (fun i => atomValue (v i.succ)) = _
    rw [lok,hf]
    exact congrArg a (Fin.cons_self_tail v)

def extendAtoms {j : ℕ} (a : (Fin j → Atom S) → D) (h : Lawful a) : Table (Stage S) j D :=
  (atoms_have_extension a h).choose

theorem extendAtoms_at {j : ℕ} (a : (Fin j → Atom S) → D) (h : Lawful a)
    (x : Fin j → Atom S) : extendAtoms a h (fun i => atomValue (x i)) = a x :=
  (atoms_have_extension a h).choose_spec x

end
end InvariantsUniversality.SuccessiveRoots
#print axioms InvariantsUniversality.SuccessiveRoots.stages_expansion
#print axioms InvariantsUniversality.SuccessiveRoots.atoms_have_extension

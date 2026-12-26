import IU15125FMQuot

/-! Term functions of the original generators. The free presentation
uses exactly the carrier universe of the given model. -/

namespace InvariantsUniversality.ResidualDetector.Whole

universe u v w
noncomputable section
open scoped Classical

namespace TermTables

variable {σ : Signature.{v}} {n : ℕ} (G : Fin n → Type u) [∀ i, AlgebraOf σ (G i)]

/-- Simultaneous table on all generators. -/
def read {V : Type w} (t : Term σ V) (a : V → ((i : Fin n) → G i)) (i : Fin n) : G i :=
  t.eval (fun x => a x i)

def Table (V : Type w) :=
  {f : (V → ((i : Fin n) → G i)) → ((i : Fin n) → G i) // ∃ t : Term σ V, f = read G t}

variable {G} {V : Type w}

def rep (b : Table (σ := σ) G V) : Term σ V := Classical.choose b.property
theorem read_rep (b : Table (σ := σ) G V) : read G (rep b) = b.val :=
  (Classical.choose_spec b.property).symm

instance : AlgebraOf σ (Table (σ := σ) G V) where
  eval o a :=
    ⟨fun j i => AlgebraOf.eval (σ := σ) (A := G i) o (fun l => (a l).val j i), by
      refine ⟨.app o (fun l => rep (a l)),?_⟩
      funext j i
      apply congrArg (AlgebraOf.eval (σ := σ) (A := G i) o)
      funext l
      exact congrFun (congrFun (read_rep (a l)).symm j) i⟩

/-- An equation of simultaneous tables yields a genuine equality at a
chosen generator, by filling unused factors arbitrarily. -/
private theorem read_component [∀ i, Nonempty (G i)] {p q : Term σ V}
    (h : read G p = read G q) (i : Fin n) (a : V → G i) : p.eval a = q.eval a := by
  let d : (i : Fin n) → G i := fun j => Classical.choice (inferInstance : Nonempty (G j))
  let b := fun x => Function.update d i (a x)
  have hb : (fun x => b x i) = a := funext (fun x => Function.update_self _ _ _)
  exact (congrArg p.eval hb.symm).trans
    ((congrFun (congrFun h b) i).trans (congrArg q.eval hb))

private theorem support {A : Type u} [AlgebraOf σ A] (t : Term σ V) :
    ∃ s : Finset V, ∀ a b : V → A, (∀ x ∈ s, a x = b x) → t.eval a = t.eval b := by
  induction t with
  | var x => exact ⟨{x},fun _ _ h => h x (Finset.mem_singleton_self x)⟩
  | app o args ih =>
    choose s hs using ih
    refine ⟨Finset.univ.biUnion s,fun a b h => ?_⟩
    exact congrArg (AlgebraOf.eval (σ := σ) (A := A) o)
      (funext (fun i => hs i a b (fun x hx => h x
        (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hx⟩))))

variable {A : Type u} [AlgebraOf σ A] {E : Set (Equation σ)} [∀ i, Nonempty (G i)]

/-- The definition of generation quantifies only over ordinary
finite-variable equations. Restricting both sides to their finite
support suffices for a table whose variables range over all of A. -/
private theorem eval_eq (hg : Generates E G) (hA : ModelsEquations E A) (hne : Nonempty A)
    {p q : Term σ A} (h : read G p = read G q) : p.eval id = q.eval id := by
  obtain ⟨u,hu⟩ := support (A := A) p
  obtain ⟨v,hv⟩ := support (A := A) q
  obtain ⟨a₀⟩ := hne
  let s := insert a₀ (u ∪ v)
  let e := Fintype.equivFin (↑s : Type _)
  let f (x : A) : Fin (Fintype.card s) :=
    if hx : x ∈ s then e ⟨x,hx⟩ else e ⟨a₀,Finset.mem_insert_self _ _⟩
  let a (i : Fin (Fintype.card s)) := (e.symm i).val
  have hf (x : A) (hx : x ∈ s) : a (f x) = x := by
    simp [a,f,hx]
  let r (x : A) : Term σ (Fin (Fintype.card s)) := .var (f x)
  let eqn : Equation σ := ⟨_,p.simultaneousSubst r,q.simultaneousSubst r⟩
  have hG (i : Fin n) (b : Fin eqn.arity → G i) : eqn.left.eval b = eqn.right.eval b := by
    apply (Term.eval_simultaneousSubst p r b).trans
    exact (read_component h i _).trans (Term.eval_simultaneousSubst q r b).symm
  have k := hg.2 A hA eqn hG a
  have hp : p.eval id = p.eval (fun x => a (f x)) :=
    hu _ _ (fun x hx => (hf x (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))).symm)
  have hq : q.eval id = q.eval (fun x => a (f x)) :=
    hv _ _ (fun x hx => (hf x (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))).symm)
  exact hp.trans ((Term.eval_simultaneousSubst p r a).symm.trans
    (k.trans ((Term.eval_simultaneousSubst q r a).trans hq.symm)))

private def evaluate (hg : Generates E G) (hA : ModelsEquations E A) (hne : Nonempty A) :
    Hom σ (Table (σ := σ) G A) A where
  toFun b := (rep b).eval id
  preserves o t := by
    apply eval_eq hg hA hne (q := Term.app o (fun l => rep (t l)))
    rw [read_rep]
    funext j i
    apply congrArg (AlgebraOf.eval (σ := σ) (A := G i) o)
    funext l
    exact congrFun (congrFun (read_rep (t l)).symm j) i

omit [∀ i, Nonempty (G i)] in
/-- Values in the finite factors separate all the tables. -/
private theorem models (hg : Generates E G) (A : Type u) :
    ModelsEquations E (Table (σ := σ) G A) := by
  intro e he t
  apply Subtype.ext
  funext j i
  let f : Hom σ (Table (σ := σ) G A) (G i) := ⟨fun x => x.val j i,fun _ _ => rfl⟩
  exact (Term.eval_hom f e.left t).trans ((hg.1 i e he _).trans (Term.eval_hom f e.right t).symm)

end TermTables

open TermTables
variable {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A]

theorem present {E : Set (Equation σ)} {n : ℕ} (G : Fin n → Type u)
    [∀ i, AlgebraOf σ (G i)] [∀ i, Nonempty (G i)] [∀ i, Finite (G i)]
    (hg : Generates E G) (hA : ModelsEquations E A) (hne : Nonempty A) :
    ∃ (B I : Type u) (_ : AlgebraOf σ B) (p : Hom σ B A)
      (f : I → B → ((i : Fin n) → G i)),
      ModelsEquations E B ∧ Function.Surjective p.toFun ∧
      (∀ j, ∀ (o : σ.Op) (a : Fin (σ.arity o) → B) (i : Fin n),
        f j (AlgebraOf.eval o a) i = AlgebraOf.eval o (fun k => f j (a k) i)) ∧
      (∀ x y, (∀ j, f j x = f j y) → x = y) := by
  refine ⟨Table (σ := σ) G A, A → ((i : Fin n) → G i), inferInstance, evaluate hg hA hne,
    fun j b => b.val j, TermTables.models hg A, ?_, fun _ _ _ _ => rfl,
    fun _ _ h => Subtype.ext (funext h)⟩
  intro a
  let b : Table (σ := σ) G A := ⟨read G (.var a),.intro (.var a) rfl⟩
  exact ⟨b,TermTables.eval_eq hg hA hne (p := rep b) (q := .var a) (read_rep b)⟩

/-- All (m+1)-variable term functions on any model are indexed by the
same finite collection of simultaneous generator tables. -/
theorem term_list {n : ℕ} (G : Fin n → Type u)
    [∀ i, AlgebraOf σ (G i)] [∀ i, Nonempty (G i)] [∀ i, Finite (G i)] (m : ℕ) :
    ∃ k : ℕ, ∀ (E : Set (Equation σ)), Generates E G →
      ∀ (A : Type u) [AlgebraOf σ A], ModelsEquations E A →
        ∃ ops : Fin k → (Fin (m+1) → A) → A,
          ∀ t : Term σ (Fin (m+1)), ∃ i, ∀ v : Fin (m+1) → A, t.eval v = ops i v := by
  let T := Table (σ := σ) G (Fin (m+1))
  let _ : Finite T := by unfold T Table; infer_instance
  let _ := Fintype.ofFinite T
  let e := Fintype.equivFin T
  refine ⟨Fintype.card T,fun E hg A _ hA => ⟨fun i => (rep (e.symm i)).eval,?_⟩⟩
  intro t
  let b : T := ⟨read G t,.intro t rfl⟩
  refine ⟨e b,?_⟩
  change ∀ v : Fin (m+1) → A, t.eval v = (rep (e.symm (e b))).eval v
  rw [e.symm_apply_apply]
  exact hg.2 A hA ⟨m+1,t,rep b⟩ (TermTables.read_component (read_rep b).symm)

end
end InvariantsUniversality.ResidualDetector.Whole

module
public import BoundaryCode14
public import GenericPartial14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.SurfaceSigns Geo Uniform.Capture14
variable {S I J : Type} {n : ℕ}
/-- First-order ordered-field relations augmented with unary oracle tests.
The oracle argument can depend algebraically on ALL variables in scope,
including the output and any of the alternating algebraic witnesses. -/
inductive OracleRule (I J : Type) : ℕ→Type 1
  | semi {n:ℕ} (F : (I→ℝ)→Set (Space n)) (h : Format false F) : OracleRule I J n
  | probe {n:ℕ} (j : J) (p : MvPolynomial (I ⊕ Fin n) ℝ) : OracleRule I J n
  | neg {n:ℕ} : OracleRule I J n→OracleRule I J n
  | both {n:ℕ} : OracleRule I J n→OracleRule I J n→OracleRule I J n
  | some {n:ℕ} : OracleRule I J (n+1)→OracleRule I J n
def OracleRule.holds : {n : ℕ}→OracleRule I J n→(J→ℝ→Prop)→(I→ℝ)→Space n→Prop
  | _,.semi F _,_,d,w=>w∈F d
  | _,.probe j p,O,d,w=>O j (MvPolynomial.eval (Sum.elim d w) p)
  | _,.neg c,O,d,w=>¬c.holds O d w
  | _,.both c e,O,d,w=>c.holds O d w ∧ e.holds O d w
  | _,.some c,O,d,w=>∃t,c.holds O d (Local.put t w)
def OracleRule.slots (I J : Type) (k : J→ℕ) := I ⊕ (Σj:J,Fin (k j) × Fin 4)
def OracleRule.decoded (k:J→ℕ) (v:slots I J k→ℝ) (j t) :=
  ∃i,bandCode (fun a=>v (.inr ⟨j,i,a⟩)) t
theorem OracleRule.compile (c : OracleRule I J n) (k:J→ℕ) :
    Format false (fun v:slots I J k→ℝ=>{w|c.holds (decoded k v) (v ∘ Sum.inl) w}) := by
  induction c with
  | semi F h =>
    apply Generic14.format_of;intro α U x z hx hz
    exact evalFormat h (fun i=>hx (.inl i)) hz
  | probe j p =>
    apply Generic14.format_of;intro α U x z hx hz
    apply form_some (p:=fun i a=>bandCode (fun b=>x a (.inr ⟨j,i,b⟩)) (MvPolynomial.eval (Sum.elim (x a ∘ Sum.inl) (z a)) p))
    intro i
    apply bandCode_form (fun b=>hx (.inr ⟨j,i,b⟩))
    apply coeffExpr p
    rintro (i|v)
    · exact hx (.inl i)
    exact hz v
  | neg c h =>
    apply Generic14.format_of;intro α U x z hx hz
    exact (evalFormat h hx hz).neg
  | both c e hc he =>
    apply Generic14.format_of;intro α U x z hx hz
    exact (evalFormat hc hx hz).conj (evalFormat he hx hz)
  | some c hc =>
    apply Generic14.format_of;intro α U x z hx hz
    apply Uniform.ex (fun a t=>c.holds (decoded k (x a)) (x a ∘ Sum.inl) (Local.put t (z a)))
    exact evalFormat hc (Uniform.wv hx) (putTerms (Uniform.fresh false _) (Uniform.wv hz))

/-- One nonlinear witness may call any number of already prepared unary
subqueries on polynomial expressions in the full algebraic context. -/
theorem oracle_projection {P:J→S×ℝ→Prop} (hp:∀j,BoundaryFinite (P j))
    (path : Fin n→Circuit.Code S) (q : S→I→ℝ) (c : OracleRule I J (n+1)) :
    BoundaryFinite (fun z:S×ℝ=>∃t,c.holds (fun j u=>P j (z.1,u)) (q z.1)
      (Local.put z.2 (fun j=>(path j).run z.1 t))) := by
  classical
  choose k d hd using fun j=>boundary_code (hp j)
  let par (x:S) : OracleRule.slots I J k→ℝ := Sum.elim (q x) (fun u=> d u.1 x u.2)
  have e (x:S) : OracleRule.decoded k (par x)=fun j u=>P j (x,u) := by
    funext j u;exact propext (hd j x u).symm
  have eb (x:S) : par x ∘ Sum.inl=q x := rfl
  have fixed := circuit_witness_boundary path par (c.compile k)
  change BoundaryFinite (fun z:S×ℝ=>∃t,c.holds (OracleRule.decoded k (par z.1)) (par z.1 ∘ Sum.inl)
    (Local.put z.2 (fun j=>(path j).run z.1 t))) at fixed
  simpa only [e,eb] using fixed
/-- Arbitrarily deep, branching witness syntax. Ancestor/descendant
blocks communicate via the scalar argument of each unary subquery.
This does NOT include cyclic/multivariate nonlinear witness dependence. -/
inductive WitnessTree (S : Type) : (S×ℝ→Prop)→Prop
  | atom {P:S×ℝ→Prop} : BoundaryFinite P → WitnessTree S P
  | boolean {J:Type} [Fintype J] {P:J→S×ℝ→Prop} (check:(J→Prop)→Prop)
      (h:∀j,WitnessTree S (P j)) : WitnessTree S (fun z=>check (fun j=>P j z))
  | project {I J : Type} {n : ℕ} {P:J→S×ℝ→Prop} (path:Fin n→Circuit.Code S) (q:S→I→ℝ)
      (c:OracleRule I J (n+1)) (h:∀j,WitnessTree S (P j)) :
      WitnessTree S (fun z=>∃t,c.holds (fun j u=>P j (z.1,u)) (q z.1)
        (Local.put z.2 (fun j=>(path j).run z.1 t)))
theorem WitnessTree.boundary {P:S×ℝ→Prop} (h:WitnessTree S P) : BoundaryFinite P := by
  induction h with
  | atom h => exact h
  | boolean check h ih => exact finite_boolean_boundaries ih check
  | project path q c h ih => exact oracle_projection ih path q c
end EAC.ResultI.Count.HP.Local.Real14.Pfaff

import IUPrintedBorelHostFinalStock

open Set Function
open scoped Classical Cardinal
namespace InvariantsUniversality.MarkedTable

noncomputable section
universe u v k l

inductive HostGroupSymbol
  | mul | inv | one
  deriving DecidableEq

instance : Countable HostGroupSymbol := by
  let f : HostGroupSymbol→Fin 3
    | .mul => 0
    | .inv => 1
    | .one => 2
  exact Function.Injective.countable (f:=f) (by intro a b h; cases a <;> cases b <;> first | rfl | cases h)

abbrev HostGroupSymbol.arity : HostGroupSymbol→ℕ
  | .mul => 2
  | .inv => 1
  | .one => 0

abbrev HostGroupTerm (V : Type v) := FieldcutTerm HostGroupSymbol.arity V

def hostGroupMul {V : Type v} (a b : HostGroupTerm V) : HostGroupTerm V :=
  .apply .mul (Fin.cases a (fun _=>b))

def hostGroupInv {V : Type v} (a : HostGroupTerm V) : HostGroupTerm V := .apply .inv (fun _=>a)
def hostGroupOne {V : Type v} : HostGroupTerm V := .apply .one Fin.elim0

theorem hostGroupTerm_eval_mul {G : Type u} {V : Type v}
    (op : ∀ s : HostGroupSymbol,(Fin s.arity→G)→G) (p : V→G) (a b : HostGroupTerm V) :
    (hostGroupMul a b).eval op p=op .mul (Fin.cases (a.eval op p) (fun _=>b.eval op p)) := by
  apply congrArg (op .mul)
  funext i
  fin_cases i <;> rfl

theorem hostGroupTerm_eval_inv {G : Type u} {V : Type v}
    (op : ∀ s : HostGroupSymbol,(Fin s.arity→G)→G) (p : V→G) (a : HostGroupTerm V) :
    (hostGroupInv a).eval op p=op .inv (fun _=>a.eval op p) := rfl

theorem hostGroupTerm_eval_one {G : Type u} {V : Type v}
    (op : ∀ s : HostGroupSymbol,(Fin s.arity→G)→G) (p : V→G) :
    (hostGroupOne : HostGroupTerm V).eval op p=op .one Fin.elim0 :=
  congrArg (op .one) (funext fun i=>i.elim0)

def hostGroupOps {G : Type u} [Group G] :
    ∀ s : HostGroupSymbol,(Fin s.arity→G)→G
  | .mul,p => p 0 * p 1
  | .inv,p => (p 0)⁻¹
  | .one,_ => 1

def hostGroupEq {n : ℕ} (a b : HostGroupTerm (Fin n)) : HostHornClause HostGroupSymbol.arity n :=
  ⟨[],some (a,b)⟩

inductive HostGroupLaw
  | assoc | leftOne | rightOne | inverse

def hostGroupLaw : HostGroupLaw→Σ n,HostHornClause HostGroupSymbol.arity n
  | .assoc =>
    ⟨3,hostGroupEq (hostGroupMul (hostGroupMul (.var 0) (.var 1)) (.var 2))
      (hostGroupMul (.var 0) (hostGroupMul (.var 1) (.var 2)))⟩
  | .leftOne => ⟨1,hostGroupEq (hostGroupMul hostGroupOne (.var 0)) (.var 0)⟩
  | .rightOne => ⟨1,hostGroupEq (hostGroupMul (.var 0) hostGroupOne) (.var 0)⟩
  | .inverse => ⟨1,hostGroupEq (hostGroupMul (hostGroupInv (.var 0)) (.var 0)) hostGroupOne⟩

abbrev hostGroupLaws : HostHornTheory HostGroupSymbol.arity := range hostGroupLaw

theorem hostGroupEq_holds_iff {G : Type u} {n : ℕ}
    (op : ∀ s : HostGroupSymbol,(Fin s.arity→G)→G)
    (p : Fin n→G) (a b : HostGroupTerm (Fin n)) :
    (hostGroupEq a b).Holds op p ↔ a.eval op p=b.eval op p :=
  ⟨fun h=>h (fun _ hq=>(List.not_mem_nil hq).elim),fun h _=>h⟩

theorem hostGroupLaws_model (G : Type u) [Group G] :
    HostHornModels hostGroupLaws (@hostGroupOps G _) := by
  have all (i : HostGroupLaw) (p : Fin (hostGroupLaw i).1→G) :
      (hostGroupLaw i).2.Holds (@hostGroupOps G _) p := by
    cases i
    · exact (hostGroupEq_holds_iff hostGroupOps p _ _).2 (mul_assoc _ _ _)
    · exact (hostGroupEq_holds_iff hostGroupOps p _ _).2 (one_mul _)
    · exact (hostGroupEq_holds_iff hostGroupOps p _ _).2 (mul_one _)
    · exact (hostGroupEq_holds_iff hostGroupOps p _ _).2 (inv_mul_cancel _)
  intro c p
  obtain ⟨i,hi⟩ := c.property
  have h := all i
  rw [hi] at h
  exact h p

/-- These are genuine group laws on the very same three operations,
not a weaker algebraic carrier or a weakened notion of embedding. -/
theorem hostGroupLaws_iff {G : Type u}
    (op : ∀ s : HostGroupSymbol,(Fin s.arity→G)→G) :
    HostHornModels hostGroupLaws op ↔ ∃ g : Group G,op=@hostGroupOps G g := by
  constructor
  · intro h
    let μ (a b : G) := op .mul (Fin.cases a (fun _=>b))
    let j (a : G) := op .inv (fun _=>a)
    let e := op .one Fin.elim0
    have assoc (a b c : G) : μ (μ a b) c=μ a (μ b c) := by
      let p : Fin 3→G := Fin.cases a (Fin.cases b (fun _=>c))
      have h' := h ⟨hostGroupLaw .assoc,mem_range_self _⟩ p
      let A : HostGroupTerm (Fin 3) := hostGroupMul (hostGroupMul (.var 0) (.var 1)) (.var 2)
      let B : HostGroupTerm (Fin 3) := hostGroupMul (.var 0) (hostGroupMul (.var 1) (.var 2))
      have q := (hostGroupEq_holds_iff op p A B).1 h'
      have p₀ : p 0=a := rfl
      have p₁ : p 1=b := rfl
      have p₂ : p 2=c := rfl
      simpa only [A,B,μ,hostGroupTerm_eval_mul,FieldcutTerm.eval,p₀,p₁,p₂] using q
    have left (a : G) : μ e a=a := by
      have h' := h ⟨hostGroupLaw .leftOne,mem_range_self _⟩ (fun _=>a)
      have q := (hostGroupEq_holds_iff op (fun _ : Fin 1=>a)
        (hostGroupMul hostGroupOne (.var 0)) (.var 0)).1 h'
      simpa only [μ,e,hostGroupTerm_eval_mul,hostGroupTerm_eval_one,FieldcutTerm.eval] using q
    have right (a : G) : μ a e=a := by
      have h' := h ⟨hostGroupLaw .rightOne,mem_range_self _⟩ (fun _=>a)
      have q := (hostGroupEq_holds_iff op (fun _ : Fin 1=>a)
        (hostGroupMul (.var 0) hostGroupOne) (.var 0)).1 h'
      simpa only [μ,e,hostGroupTerm_eval_mul,hostGroupTerm_eval_one,FieldcutTerm.eval] using q
    have ican (a : G) : μ (j a) a=e := by
      have h' := h ⟨hostGroupLaw .inverse,mem_range_self _⟩ (fun _=>a)
      have q := (hostGroupEq_holds_iff op (fun _ : Fin 1=>a)
        (hostGroupMul (hostGroupInv (.var 0)) (.var 0)) hostGroupOne).1 h'
      simpa only [μ,j,e,hostGroupTerm_eval_mul,hostGroupTerm_eval_inv,hostGroupTerm_eval_one,FieldcutTerm.eval] using q
    let g : Group G := {
      mul := μ
      inv := j
      one := e
      mul_assoc := assoc
      one_mul := left
      mul_one := right
      inv_mul_cancel := ican }
    refine ⟨g,?_⟩
    funext s p
    cases s with
    | mul =>
      change op .mul p=op .mul (Fin.cases (p 0) (fun _=>p 1))
      apply congrArg (op .mul)
      funext i
      fin_cases i <;> rfl
    | inv =>
      change op .inv p=op .inv (fun _=>p 0)
      apply congrArg (op .inv)
      funext i
      fin_cases i
      rfl
    | one =>
      change op .one p=op .one Fin.elim0
      exact congrArg (op .one) (funext fun i=>i.elim0)
  · rintro ⟨g,rfl⟩
    exact @hostGroupLaws_model G g

theorem hostGroupVariety_models {G : Type u} [Group G]
    (T : HostHornTheory HostGroupSymbol.arity) (m : HostHornModels T (@hostGroupOps G _)) :
    HostHornModels (hostGroupLaws∪T) (@hostGroupOps G _) := by
  intro c p h
  rcases c.property with h₀|h₁
  · exact hostGroupLaws_model G ⟨c.val,h₀⟩ p h
  · exact m ⟨c.val,h₁⟩ p h

theorem hostGroupVariety_recovers {G : Type u}
    (T : HostHornTheory HostGroupSymbol.arity)
    (op : ∀ s : HostGroupSymbol,(Fin s.arity→G)→G)
    (h : HostHornModels (hostGroupLaws∪T) op) :
    ∃ g : Group G,op=@hostGroupOps G g ∧ HostHornModels T (@hostGroupOps G g) := by
  obtain ⟨g,hg⟩ := (hostGroupLaws_iff op).1 (fun c=>h ⟨c.val,Or.inl c.property⟩)
  exact ⟨g,hg,hg ▸ (fun c=>h ⟨c.val,Or.inr c.property⟩)⟩

def hostCommutatorTerm : HostGroupTerm (Fin 1⊕Fin 1) :=
  hostGroupMul (hostGroupMul (.var (.inl 0)) (.var (.inr 0)))
    (hostGroupInv (hostGroupMul (.var (.inr 0)) (.var (.inl 0))))

/-- Group variety specialization of 16.2.8: arbitrary equational
theories are included, with no presentation restriction on the
noncommuting witness group. The Horn version is also valid. -/
theorem printed_borel_group_variety_hosts {G : Type u} [Group G]
    (T : HostHornTheory HostGroupSymbol.arity) (model : HostHornModels T (@hostGroupOps G _))
    (x y : G) (noncommute : x*y≠y*x) :
    ((#HostBorelPoolIndex : Cardinal.{1})=ℵ₁ ∧
      ∃ family : HostBorelPoolIndex→NativeBorelModel.{0,0} (hostGroupLaws∪T),
        ∀ guest : NativeBorelModel.{v,0} (hostGroupLaws∪T),
          ∃ i,guest.toNativeBorelAlgebra.Embeds (family i).toNativeBorelAlgebra) ∧
    ∀ {I : Type l},(#I : Cardinal.{l})<ℵ₁→
      ∀ hosts : I→NativeBorelAlgebra.{k,0} HostGroupSymbol.arity,
        ∃ guest : NativeBorelModel.{u,0} (hostGroupLaws∪T),
          ∀ i,¬guest.toNativeBorelAlgebra.Embeds (hosts i) := by
  let P : HostAlgebraWitness.{u,0} (hostGroupLaws∪T) :=
    ⟨G,hostGroupOps,hostGroupVariety_models T model,1,by intro s; cases s <;> simp [hostGroupOps]⟩
  apply printed_borel_hosts_and_interaction (hostGroupLaws∪T) P (fun _=>1) (fun _=>x)
    (fun _=>1) (fun _=>y) hostCommutatorTerm
  · change (1*1 : G)*(1*1)⁻¹=(1*y)*(y*1)⁻¹
    simp
  · change (x*1)*(1*x)⁻¹≠(x*y)*(y*x)⁻¹
    intro eq
    have h : (x*y)*(y*x)⁻¹=1 := by simpa using eq.symm
    exact noncommute (eq_of_mul_inv_eq_one h)

#print axioms hostGroupVariety_recovers
#print axioms printed_borel_group_variety_hosts

end
end InvariantsUniversality.MarkedTable

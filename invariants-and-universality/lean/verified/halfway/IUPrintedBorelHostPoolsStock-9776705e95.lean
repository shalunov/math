import IUPrintedBorelHostGuestEncodingStock

open Set Function MeasureTheory MeasurableSpace
open scoped Classical Ordinal Cardinal
namespace InvariantsUniversality.MarkedTable
open InvariantsUniversality.Transport.SimultaneousImprovement

noncomputable section
universe u v w

def hostFiniteProduct_zero {Z : Type u} {X : Type v} [MeasurableSpace Z] [MeasurableSpace X]
    [LinearOrder Z] {S : Type w} {arity : S→ℕ} (F : HostProductField Z X arity) :
    HostFiniteProduct F := ⟨⟨0,Fin.elim0⟩,⟨fun i=>i.elim0,fun i=>i.elim0⟩,fun i=>i.elim0⟩

theorem hostFiniteProduct_eval_zero {Z : Type u} {X : Type v} [MeasurableSpace Z] [MeasurableSpace X]
    [LinearOrder Z] {S : Type w} {arity : S→ℕ} (F : HostProductField Z X arity) (z : Z) :
    hostFiniteProduct_eval F (hostFiniteProduct_zero F) z=F.default z := by
  exact hostSupportRead_noSlot F.default (p:=⟨0,Fin.elim0⟩) (fun i=>i.elim0)

section Upper
variable {S : Type w} [Countable S] {arity : S→ℕ} (T : HostHornTheory arity)

def hostSingletonModel (P : NativeBorelModel.{u,w} T) : NativeBorelModel.{w,w} T where
  carrier := PUnit.{w+1}
  ms := ⊤
  std := by
    let _ : MeasurableSpace PUnit.{w+1} := ⊤
    let _ : MeasurableSingletonClass PUnit.{w+1} := ⟨fun _=>trivial⟩
    exact inferInstance
  op := fun _ _=>PUnit.unit
  measurable_op := fun _=>measurable_const
  model := by
    apply hostHornModels_of_dependentPower (Z:=Unit) (K:=fun _=>P.carrier) T _
      (fun _=>P.toNativeBorelAlgebra.op) (fun _ _=>P.zero)
    · intro x y _
      exact Subsingleton.elim x y
    · intro s x z
      exact (P.op_zero s).symm
    · exact fun _=>P.model
  zero := PUnit.unit
  op_zero := fun _=>rfl

def hostStratumPool (a b : HostBorelStage)
    (hne : (hostValidStratumSet T a b).Nonempty) : NativeBorelModel.{w,w} T := by
  let B := hostValidStratumSet T a b
  let _ : StandardBorelSpace B := (hostValidStratum_measurable T a b).standardBorel
  let _ : Nonempty B := Set.nonempty_coe_sort.2 hne
  let O := exists_measurable_linearOrder B
  let _ : LinearOrder B := O.choose
  let F := hostValidBankField arity T a B (hostValidStratum_valid T a b)
  exact {
    carrier := HostFiniteProduct F
    ms := inferInstance
    std := hostFiniteProduct_standardBorel F O.choose_spec
    op := hostFiniteProduct_op F
    measurable_op := fun s=>hostFiniteProduct_op_measurable F O.choose_spec s
    model := hostValidBankFiniteProduct_model arity T a B (hostValidStratum_valid T a b)
    zero := hostFiniteProduct_zero F
    op_zero := fun s=>by
      apply hostFiniteProduct_eval_injective F
      funext z
      rw [hostFiniteProduct_op_eval,hostFiniteProduct_eval_zero]
      change F.operation s z (fun i=>hostFiniteProduct_eval F (hostFiniteProduct_zero F) z)=F.default z
      simp only [hostFiniteProduct_eval_zero]
      exact F.operation_default s z }

theorem hostBankFactor_embeds_pool (a b : HostBorelStage) (p : hostValidStratumSet T a b)
    (hne : (hostValidStratumSet T a b).Nonempty) :
    (hostNativeBankStructure T a p.val (hostValidStratum_valid T a b p.val p.property)).Embeds
      (hostStratumPool T a b hne).toNativeBorelAlgebra := by
  let B := hostValidStratumSet T a b
  let _ : StandardBorelSpace B := (hostValidStratum_measurable T a b).standardBorel
  let O := exists_measurable_linearOrder B
  let _ : LinearOrder B := O.choose
  let F := hostValidBankField arity T a B (hostValidStratum_valid T a b)
  exact ⟨hostFiniteProduct_insert F p,hostFiniteProduct_insert_measurable F O.choose_spec p,
    hostFiniteProduct_insert_injective F p,hostFiniteProduct_insert_hom F p⟩

abbrev HostBorelPoolIndex := HostBorelStage×HostBorelStage

def hostBorelPoolFamily (witness : NativeBorelModel.{u,w} T) (p : HostBorelPoolIndex) :
    NativeBorelModel.{w,w} T :=
  if h : (hostValidStratumSet T p.1 p.2).Nonempty then hostStratumPool T p.1 p.2 h
  else hostSingletonModel T witness

theorem hostBorelPoolFamily_covers (witness : NativeBorelModel.{u,w} T)
    (guest : NativeBorelModel.{v,w} T) :
    ∃ i,guest.toNativeBorelAlgebra.Embeds (hostBorelPoolFamily T witness i).toNativeBorelAlgebra := by
  obtain ⟨a,p,hp,e⟩ := hostNativeModel_into_bank T guest
  obtain ⟨b,hb⟩ := hostValidStratum_covers T a p hp
  refine ⟨(a,b),?_⟩
  rw [hostBorelPoolFamily,dite_eq_left ⟨p,hb⟩]
  exact e.trans (hostBankFactor_embeds_pool T a b ⟨p,hb⟩ ⟨p,hb⟩)

end Upper

#print axioms hostStratumPool
#print axioms hostBorelPoolFamily_covers

end
end InvariantsUniversality.MarkedTable

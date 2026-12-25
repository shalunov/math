import IUGregoryActualRawTupleSnoc
import IUGregoryActualFreshDepthKeyChildren
import IUGregoryActualPairPacketProjection
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def RawValuationKey {D : Type u} (R : D→D→Prop) (key root width env : D) : Prop :=
  ∃ assignment,ModelsSetPair R key root assignment ∧ ModelsSetPair R assignment width env

theorem RawValuationKey.components_unique {D : Type u} {R : D→D→Prop}
    {key root width env root' width' env' : D}
    (h : RawValuationKey R key root width env) (h' : RawValuationKey R key root' width' env') :
    root=root' ∧ width=width' ∧ env=env' := by
  obtain ⟨a,first,second⟩ := h
  obtain ⟨b,first',second'⟩ := h'
  obtain ⟨hr,rfl⟩ := first.components_unique first'
  exact ⟨hr,second.components_unique second'⟩

theorem actual_valuation_key_exists {D : Type u} {R : D→D→Prop}
    (pair : ∀ a b,∃ p,ModelsSetPair R p a b) (root width env : D) :
    ∃ key,RawValuationKey R key root width env := by
  obtain ⟨pack,hPack⟩ := pair width env
  obtain ⟨key,hKey⟩ := pair root pack
  exact ⟨key,pack,hKey,hPack⟩

def RawValuationKeyBelow {D : Type u} (R : D→D→Prop) (neg binder all childKey parentKey : D) : Prop :=
  ∃ root w v child w' v',RawValuationKey R parentKey root w v ∧ RawValuationKey R childKey child w' v' ∧
    DirectPhysicalChild R neg binder all child root

theorem valuation_key_accessible {D : Type u} {R : D→D→Prop}
    (neg binder all : D) {root : D} (ac : Acc R root) :
    ∀ key w v,RawValuationKey R key root w v→Acc (RawValuationKeyBelow R neg binder all) key := by
  have ac' := directPhysicalChild_acc_of_raw_acc neg binder all ac
  clear ac
  induction ac' with
  | intro x _ h =>
    intro key w v located
    refine Acc.intro key ?_
    rintro key' ⟨parent,pw,pv,child,cw,cv,hParent,hChild,step⟩
    have he := (located.components_unique hParent).1
    exact h child (he.symm ▸ step) key' cw cv hChild

namespace DeltaFormula

def rawValuationKeyF {n : ℕ} (key root width env : Fin n) : DeltaFormula n :=
  bindActualPair key (fun up p pack => (DeltaFormula.equal p (up root)).and (actualPair pack (up width) (up env)))

theorem realize_rawValuationKeyF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (key root width env : Fin n) (t : Fin n→D) :
    (rawValuationKeyF key root width env).realize R t ↔
      RawValuationKey R (t key) (t root) (t width) (t env) := by
  unfold rawValuationKeyF
  refine (realize_bindActualPair_of_exactRead R _ _ _
    (fun p pack=>p=t root ∧ ModelsSetPair R pack (t width) (t env)) ?_).trans ?_
  · intro ss p rr pack
    simp [DeltaFormula.realize,realize_actualPair]
  · constructor
    · rintro ⟨p,pack,h,rfl,hP⟩
      exact ⟨pack,h,hP⟩
    · rintro ⟨pack,h,hP⟩
      exact ⟨t root,pack,h,rfl,hP⟩

def rawValuationExtensionEvidenceF : DeltaFormula 6 :=
  bindActualPair 5 (fun up key env=>
    (rawValuationKeyF key (up 0) (up 2) env).and (rawTupleSnocF (up 3) (up 1) (up 4) env))

theorem realize_rawValuationExtensionEvidenceF {D : Type u} (R : D→D→Prop)
    (child width nextWidth old value evidence : D) :
    rawValuationExtensionEvidenceF.realize R ![child,width,nextWidth,old,value,evidence] ↔
      ∃ key env,ModelsSetPair R evidence key env ∧
        RawValuationKey R key child nextWidth env ∧ RawTupleSnoc R old width value env := by
  unfold rawValuationExtensionEvidenceF
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun key env=>RawValuationKey R key child nextWidth env ∧ RawTupleSnoc R old width value env) ?_).trans ?_
  · intro ss key rr env
    simp [DeltaFormula.realize,realize_rawValuationKeyF,realize_rawTupleSnocF]
  · rfl

end DeltaFormula

/-- One actual child bank for all candidate values in the
literal bounded numeral set. Each key contains the exactly
snoc-extended old assignment graph, not a new model or an
unrelated assignment. -/
theorem actual_valuation_extension_keys {D : Type u} {R : D→D→Prop}
    (pair : ∀ a b,∃ p,ModelsSetPair R p a b) (ins : HasInternalInsert R)
    (coll : CollectsBoundedOverTuple R) (sep : SeparatesBoundedPredicates R) (union : HasInternalUnion R)
    (child width nextWidth old values : D) :
    ∃ children,
      (∀ key,R key children→∃ value env,R value values ∧
        RawValuationKey R key child nextWidth env ∧ RawTupleSnoc R old width value env) ∧
      (∀ value,R value values→∃ key env,R key children ∧
        RawValuationKey R key child nextWidth env ∧ RawTupleSnoc R old width value env) := by
  let q := DeltaFormula.rawValuationExtensionEvidenceF
  let par := (![child,width,nextWidth,old] : Fin 4→D)
  have read (v ev : D) : q.realize R (Fin.append par ![v,ev]) ↔
      ∃ key env,ModelsSetPair R ev key env ∧
        RawValuationKey R key child nextWidth env ∧ RawTupleSnoc R old width v env := by
    have e : Fin.append par ![v,ev] = ![child,width,nextWidth,old,v,ev] := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact DeltaFormula.realize_rawValuationExtensionEvidenceF R child width nextWidth old v ev
  have ready (v : D) (_ : R v values) : ∃ ev,q.realize R (Fin.append par ![v,ev]) := by
    obtain ⟨env,hEnv⟩ := actual_tuple_snoc_exists pair ins old width v
    obtain ⟨key,hKey⟩ := actual_valuation_key_exists pair child nextWidth env
    obtain ⟨ev,hEv⟩ := pair key env
    exact ⟨ev,(read v ev).mpr ⟨key,env,hEv,hKey,hEnv⟩⟩
  have split (v ev : D) (h : q.realize R (Fin.append par ![v,ev])) :
      ∃ key env,ModelsSetPair R ev key env := by
    obtain ⟨key,env,hEv,_,_⟩ := (read v ev).mp h
    exact ⟨key,env,hEv⟩
  obtain ⟨children,hOnly,hEach⟩ := actual_bounded_pair_packet_collection R coll sep union
    4 q par values ready split
  refine ⟨children,?_ ,?_⟩
  · intro key hk
    obtain ⟨v,ev,env,hv,hQ,hEv⟩ := hOnly key hk
    obtain ⟨key',env',hEv',hKey,hEnv⟩ := (read v ev).mp hQ
    obtain ⟨rfl,rfl⟩ := hEv.components_unique hEv'
    exact ⟨v,env,hv,hKey,hEnv⟩
  · intro v hv
    obtain ⟨key,ev,env,hk,hQ,hEv⟩ := hEach v hv
    obtain ⟨key',env',hEv',hKey,hEnv⟩ := (read v ev).mp hQ
    obtain ⟨e1,e2⟩ := hEv.components_unique hEv'
    exact ⟨key,env,hk,e1.symm ▸ e2.symm ▸ hKey,e2.symm ▸ hEnv⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.valuation_key_accessible
#print axioms InvariantsUniversality.GregoryFragment.actual_valuation_extension_keys

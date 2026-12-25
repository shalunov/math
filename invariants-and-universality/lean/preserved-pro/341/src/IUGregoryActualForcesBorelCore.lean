import IUGregoryActualEnumerationFiniteBooleanConnectives
import Mathlib.Order.Hom.CompleteLattice

universe u v

namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory
open InvariantsUniversality.GregoryFragment
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {B : Type u} {C : Type v} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]

def ForcesBorel (V : ℕ→ℕ→B) (E : Set ValueList) : Prop :=
  ∃ c : EnumerationTest,E={x | c.eval x} ∧ enumerationBooleanValue V c=⊤

namespace ForcesBorel
variable {V : ℕ→ℕ→B} {E F : Set ValueList}

theorem monotone (h : ForcesBorel V E) (mF : MeasurableSet F) (sub : E⊆F) :
    ForcesBorel V F := by
  obtain ⟨c,rfl,h⟩:=h
  obtain ⟨d,e⟩:=EnumerationTest.exists_code_of_borel mF
  refine ⟨d,e,?_⟩
  have interEq : ∀ x,(enumerationAnd c d).eval x↔c.eval x := fun x=>
    (enumerationAnd_read _ _ x).trans
      ⟨And.left,fun hc=>⟨hc,by have hF := sub hc; rwa [e] at hF⟩⟩
  have eq := enumerationBoolean_ext V _ _ interEq
  rw [enumerationAnd_value,h,top_inf_eq] at eq
  exact eq

theorem inter (h : ForcesBorel V E) (k : ForcesBorel V F) : ForcesBorel V (E∩F) := by
  obtain ⟨c,rfl,hc⟩:=h
  obtain ⟨d,rfl,hd⟩:=k
  refine ⟨enumerationAnd c d,?_ ,?_⟩
  · ext x
    exact (enumerationAnd_read c d x).symm
  · rw [enumerationAnd_value,hc,hd,inf_idem]

theorem iInter {I : Type*} [Countable I] (E : I→Set ValueList) (H : ∀ i,ForcesBorel V (E i)) :
    ForcesBorel V (⋂ i,E i) := by
  classical
  rcases isEmpty_or_nonempty I with hI|hI
  · let c := EnumerationTest.neg (.conjunction (fun _=>.atom 0 0 true))
    let d := enumerationOr c (.neg c)
    refine ⟨d,?_,?_⟩
    · ext x
      rw [mem_iInter]
      exact ⟨fun _=>(enumerationOr_read _ _ _).mpr (Classical.em _),fun _ i=>hI.elim i⟩
    · rw [enumerationOr_value]
      exact sup_compl_eq_top
  · choose c e h using H
    obtain ⟨f,hf⟩:=exists_surjective_nat I
    refine ⟨.conjunction (c∘f),?_,?_⟩
    · ext x
      rw [mem_iInter]
      change (∀ i,x∈E i)↔(∀ n,(c (f n)).eval x)
      exact ⟨fun W n=>by have k:=W (f n); rw [e (f n)] at k; exact k,
        fun W i=>by obtain ⟨n,rfl⟩:=hf i; rw [e (f n)]; exact W n⟩
    · change (⨅ n,enumerationBooleanValue V (c (f n)))=⊤
      simp only [h,iInf_const]

theorem pointExists [Nontrivial B] (H : ForcesBorel V E) : E.Nonempty := by
  obtain ⟨c,e,h⟩:=H
  obtain ⟨R,_,rH⟩:=exists_booleanRead_respecting (enumerationBooleanCovers_countable V c)
    (fun _=>enumerationBooleanCovers_top V c) (top_ne_bot : (⊤ : B)≠⊥)
  refine ⟨booleanReadEnumeration R V,?_⟩
  rw [e]
  apply (enumerationBoolean_read V c R rH).mp
  rw [h]
  exact R.one

/-- To prove a name satisfies a Borel property it suffices that
every proper read satisfying some fixed countable bank of cover
tests satisfies the property. The bank may contain large covers. -/
theorem of_reads (mE : MeasurableSet E) (D : Set (Set B)) (hD : D.Countable)
    (tops : ∀ S∈D,sSup S=⊤)
    (H : ∀ R : BooleanRead B,R.respects D→booleanReadEnumeration R V∈E) :
    ForcesBorel V E := by
  obtain ⟨c,e⟩:=EnumerationTest.exists_code_of_borel mE
  refine ⟨c,e,?_⟩
  by_contra hn
  let b := (enumerationBooleanValue V c)ᶜ
  have hb : b≠⊥ := by simpa [b] using hn
  obtain ⟨R,rB,rs⟩:=exists_booleanRead_respecting (hD.union (enumerationBooleanCovers_countable V c))
    (by rintro S (h|h); exact tops S h; exact enumerationBooleanCovers_top V c h) hb
  have xE := H R (fun S h=>rs S (Or.inl h))
  rw [e] at xE
  have k := (enumerationBoolean_read V c R (fun S h=>rs S (Or.inr h))).mpr xE
  exact R.not_compl k rB

end ForcesBorel

theorem enumerationBoolean_map (f : CompleteLatticeHom B C) (V : ℕ→ℕ→B) (c : EnumerationTest) :
    f (enumerationBooleanValue V c)=enumerationBooleanValue (fun i k=>f (V i k)) c := by
  induction c with
  | atom i k b => cases b <;> simp [enumerationBooleanValue,map_compl']
  | neg c ih => simp only [enumerationBooleanValue,map_compl',ih]
  | conjunction cs ih => simp only [enumerationBooleanValue,map_iInf,ih]

theorem ForcesBorel.map {V : ℕ→ℕ→B} {E : Set ValueList}
    (f : CompleteLatticeHom B C) (h : ForcesBorel V E) :
    ForcesBorel (fun i k=>f (V i k)) E := by
  obtain ⟨c,e,hc⟩:=h
  exact ⟨c,e,by rw [←enumerationBoolean_map,hc,map_top]⟩

def BooleanRead.pull (R : BooleanRead C) (f : CompleteLatticeHom B C) : BooleanRead B where
  yes := f ⁻¹' R.yes
  one := by change f ⊤∈R.yes; rw [map_top]; exact R.one
  zero := by change f ⊥∉R.yes; rw [map_bot]; exact R.zero
  up h z := R.up h (OrderHomClass.monotone f z)
  meet h₁ h₂ := by
    change f _∈R.yes
    rw [map_inf]
    exact R.meet h₁ h₂

theorem BooleanRead.pull_respects {R : BooleanRead C} (f : CompleteLatticeHom B C)
    {D : Set (Set B)} (h : R.respects (Set.image f '' D)) : (R.pull f).respects D := by
  intro S hs
  obtain ⟨_,⟨q,hq,rfl⟩,hr⟩:=h _ ⟨S,hs,rfl⟩
  exact ⟨q,hq,hr⟩

theorem image_booleanCovers_top {D : Set (Set B)} (f : CompleteLatticeHom B C)
    (top : ∀ S∈D,sSup S=⊤) : ∀ T∈Set.image f '' D,sSup T=⊤ := by
  rintro _ ⟨S,hs,rfl⟩
  rw [←map_sSup,top S hs,map_top]

theorem booleanReadEnumeration_pull (R : BooleanRead C) (f : CompleteLatticeHom B C) (V : ℕ→ℕ→B) :
    booleanReadEnumeration (R.pull f) V=booleanReadEnumeration R (fun i k=>f (V i k)) := rfl

end
end InvariantsUniversality.HomogeneousHost

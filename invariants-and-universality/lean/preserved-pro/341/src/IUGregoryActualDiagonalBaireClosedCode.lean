import Mathlib.Logic.Encodable.Basic
import IUGregoryActualBaireClosedSectionTrees
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory Topology
open InvariantsUniversality.OpenJoining1042.GuardedTrees
open InvariantsUniversality.OpenJoining1042.RawGuard
open InvariantsUniversality.OpenJoining1042.ClosedTrees
open scoped Classical Topology

def gregoryAddressPair (u v : Address) : ℕ :=
  Nat.pair (Encodable.encode u) (Encodable.encode v)

theorem gregoryAddressPair_inj {u v u' v' : Address}
    (h : gregoryAddressPair u v=gregoryAddressPair u' v') : u=u' ∧ v=v' := by
  have h' := congrArg Nat.unpair h
  simp only [gregoryAddressPair,Nat.unpair_pair,Prod.mk.injEq] at h'
  exact ⟨Encodable.encode_injective h'.1,Encodable.encode_injective h'.2⟩

/-- The diagonal closed code uses literal finite Baire addresses: one
Boolean answer from the first real, at the address specified by the
two exact current prefixes. -/
def gregoryDiagonalClosed : Set (Baire×Baire) :=
  {p | ∀ n,p.1 (gregoryAddressPair (finitePrefix p.1 n) (finitePrefix p.2 n))=1}

theorem gregoryDiagonalClosed_isClosed : IsClosed gregoryDiagonalClosed := by
  have tests (n : ℕ) : IsClopen {p : Baire×Baire |
      p.1 (gregoryAddressPair (finitePrefix p.1 n) (finitePrefix p.2 n))=1} := by
    refine select_clopen (fun p : Baire×Baire=>finitePrefix p.1 n)
      (fun w=>(gregory_prefix_fiber_clopen n w).preimage continuous_fst)
      (fun u=>{p : Baire×Baire | p.1 (gregoryAddressPair u (finitePrefix p.2 n))=1}) ?_
    intro u
    refine select_clopen (fun p : Baire×Baire=>finitePrefix p.2 n)
      (fun w=>(gregory_prefix_fiber_clopen n w).preimage continuous_snd)
      (fun w=>{p : Baire×Baire | p.1 (gregoryAddressPair u w)=1}) ?_
    intro w
    exact (isClopen_discrete ({1} : Set ℕ)).preimage
      ((continuous_apply (gregoryAddressPair u w)).comp continuous_fst)
  have eq : gregoryDiagonalClosed = ⋂ n : ℕ,{p : Baire×Baire |
      p.1 (gregoryAddressPair (finitePrefix p.1 n) (finitePrefix p.2 n))=1} := by
    ext p
    simp only [gregoryDiagonalClosed,mem_ofPred_eq,mem_iInter]
  rw [eq]
  exact isClosed_iInter fun n=>(tests n).isClosed

/-- Compile an actual closed Baire relation, one section address at a
time. The bits store membership in the true section tree and its
closedness is used only by the branch theorem, not by a raw WF test. -/
noncomputable def gregoryClosedSectionCode (H : Set (Baire×Baire)) : Baire :=
  fun i=>if ∃ x : Baire,∃ w : Address,
    i=gregoryAddressPair (finitePrefix x w.length) w ∧ w∈(sectionTree H x).carrier
    then 1 else 0

theorem gregoryClosedSectionCode_read (H : Set (Baire×Baire)) (x : Baire) (w : Address) :
    gregoryClosedSectionCode H (gregoryAddressPair (finitePrefix x w.length) w)=1 ↔
      w∈(sectionTree H x).carrier := by
  unfold gregoryClosedSectionCode
  constructor
  · intro h
    split at h
    · rename_i good
      obtain ⟨y,v,eq,live⟩ := good
      obtain ⟨same,ev⟩ := gregoryAddressPair_inj eq
      subst v
      change sectionCarrier H y w at live
      change sectionCarrier H x w
      unfold sectionCarrier at live ⊢
      rwa [same]
    · contradiction
  · intro h
    have witness : ∃ y : Baire,∃ v : Address,
        gregoryAddressPair (finitePrefix x w.length) w=
          gregoryAddressPair (finitePrefix y v.length) v ∧ v∈(sectionTree H y).carrier :=
      ⟨x,w,rfl,h⟩
    exact ite_eq_left witness

theorem gregoryClosedSectionCode_branch {H : Set (Baire×Baire)} (closed : IsClosed H)
    (x z : Baire) : (x,z)∈H ↔ ∀ n,
      gregoryClosedSectionCode H (gregoryAddressPair (finitePrefix x n) (finitePrefix z n))=1 := by
  refine (section_branch_iff closed x z).symm.trans ?_
  apply forall_congr'
  intro n
  have len : (finitePrefix z n).length=n := List.length_ofFn
  simpa only [len] using (gregoryClosedSectionCode_read H x (finitePrefix z n)).symm

/-- Every actual analytic subset of Baire has a closed-section code.
The zero-length prefix is harmless, including for the empty set. -/
theorem gregoryAnalytic_baire_has_closedSectionCode (A : Set Baire) (hA : AnalyticSet A) :
    ∃ e : Baire,∀ x,x∈A ↔ ∃ z : Baire,∀ n,
      e (gregoryAddressPair (finitePrefix x n) (finitePrefix z n))=1 := by
  have basic : ∃ H : Set (Baire×Baire),IsClosed H ∧ ∀ x,x∈A↔∃ z,(x,z)∈H := by
    rw [AnalyticSet] at hA
    rcases hA with he|⟨f,fc,fr⟩
    · refine ⟨∅,isClosed_empty,fun x=>?_⟩
      simp [he]
    · refine ⟨{p | p.1=f p.2},isClosed_eq continuous_fst (fc.comp continuous_snd),fun x=>?_⟩
      rw [←fr]
      exact ⟨fun ⟨z,hz⟩=>⟨z,hz.symm⟩,fun ⟨z,hz⟩=>⟨z,hz.symm⟩⟩
  obtain ⟨H,closed,read⟩ := basic
  exact ⟨gregoryClosedSectionCode H,fun x=>(read x).trans
    (exists_congr fun z=>gregoryClosedSectionCode_branch closed x z)⟩

/-- No analytic set can be the complement of the projection of its
own universal closed-section evaluation. This is the actual diagonal
against the same finite codes, not a supplied nonanalyticity axiom. -/
theorem gregory_diagonalClosed_complement_projection_not_analytic :
    ¬ AnalyticSet {x : Baire | ¬∃ z : Baire,(x,z)∈gregoryDiagonalClosed} := by
  intro h
  obtain ⟨e,read⟩ := gregoryAnalytic_baire_has_closedSectionCode _ h
  have neg : (¬∃ z : Baire,(e,z)∈gregoryDiagonalClosed) ↔
      (∃ z : Baire,(e,z)∈gregoryDiagonalClosed) := read e
  have no : ¬∃ z : Baire,(e,z)∈gregoryDiagonalClosed :=
    fun yes=>(neg.mpr yes) yes
  exact no (neg.mp no)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.gregory_diagonalClosed_complement_projection_not_analytic

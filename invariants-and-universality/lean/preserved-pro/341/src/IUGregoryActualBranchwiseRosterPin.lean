import IUGregoryActualBorelRosterIncomparable
import IUGregoryActualBorelReadBankCovers

universe u v

namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory
open InvariantsUniversality.GregoryFragment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

variable {B : Type u} {D : Type v} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra D]

/-- A coherent Boolean countable roster has a ground pin on any
Borel homogeneous domain, whichever color is excluded. Both
obstructions use the same ground possible words. -/
theorem force_roster_pin_either_color [Nontrivial B]
    (P : IndependentBooleanProduct B B D) (V : ℕ→ℕ→B) (F : BorelReadBank)
    (H : Set ValueList) (bH : ForcesBorel V H)
    (coherent : ForcesBorel (pairedName P V V)
      {x | range (F.read (evenRead x))=range (F.read (oddRead x))})
    (homogeneous : (∀ x∈H,∀ y∈H,¬(range (F.read x)⊂range (F.read y))) ∨
      (∀ x∈H,∀ y∈H,range (F.read x)⊆range (F.read y)∨range (F.read y)⊆range (F.read x))) :
    ∃ p∈H,ForcesBorel V {x | range (F.read x)=range (F.read p)} := by
  let W := F.onName V
  let X := totalRoster W
  have same : enumerationBooleanValue (pairedName P W W) pairedRangeTest=⊤ :=
    force_pair_same_roster P V V F F coherent
  have cov : P.Covers X X := pairedRangeTest_covers P W W same
  have hLocal (i : ℕ) : (⊤ : B)≤⨆ r : X.possible,X.word i r.val :=
    P.row_locally_in_ground_support X X cov i
  have hAll (r) (hr : r∈X.possible) : X.hasWord r=⊤ :=
    P.word_possible_forces_other X X cov hr
  obtain ⟨c,ec,hc⟩:=bH
  let C := F.covers V ∪ enumerationBooleanCovers V c
  let J := ↥(insert ({⊤} : Set B) C)
  let _ : Countable J := (((F.covers_countable V).union
    (enumerationBooleanCovers_countable V c)).insert _).to_subtype
  let _ : Nonempty J := ⟨⟨{⊤},mem_insert _ _⟩⟩
  obtain ⟨e,he⟩:=exists_surjective_nat J
  let U (i : ℕ) := (e i).val
  have hU i : sSup (U i)=⊤ := by
    change sSup (e i).val=⊤
    rcases mem_insert_iff.mp (e i).2 with h|h
    · rw [h,sSup_singleton]
    · rcases h with h|h
      · exact F.covers_top V h
      · exact enumerationBooleanCovers_top V c h
  have sound (R : BooleanRead B) (hR : ∀ i,R.hits (U i)) :
      booleanReadEnumeration R V∈H ∧
        X.readRange R=range (F.read (booleanReadEnumeration R V)) := by
    have hr : R.respects C := by
      intro S hs
      obtain ⟨i,hi⟩:=he ⟨S,mem_insert_of_mem _ hs⟩
      have eq : U i=S := congrArg Subtype.val hi
      exact eq ▸ hR i
    refine ⟨?_,?_⟩
    · rw [ec]
      apply (enumerationBoolean_read V c R (fun S hs=>hr S (Or.inr hs))).mp
      rw [hc]
      exact R.one
    · change (totalRoster W).readRange R=_
      rw [totalRoster_readRange,F.read_of_respects V R (fun S hs=>hr S (Or.inl hs))]
  have read_between (S : Set (ℕ→Bool)) (ct : S.Countable) (sub : S⊆X.possible) :
      ∃ p∈H,S⊆range (F.read p) ∧ range (F.read p)⊆X.possible := by
    obtain ⟨R,hSub,hSup,rh⟩:=X.exists_read_between S ct sub hLocal hAll U hU
    obtain ⟨hR,hp⟩:=sound R rh
    exact ⟨booleanReadEnumeration R V,hR,hp ▸ hSub,hp ▸ hSup⟩
  have cnt : X.possible.Countable := by
    by_contra unc
    rcases homogeneous with anti|chain
    · obtain ⟨R,S,lt,h⟩:=X.two_reads_of_uncountable unc hLocal hAll U hU
      obtain ⟨rH,rEq⟩:=sound R (fun i=>(h i).1)
      obtain ⟨sH,sEq⟩:=sound S (fun i=>(h i).2)
      exact anti _ rH _ sH (sEq ▸ rEq ▸ lt)
    · have mH : MeasurableSet H := ec.symm ▸ c.eval_borel
      let _ : StandardBorelSpace H := mH.standardBorel
      have un : ¬(⋃ p : H,range (F.read p.val)).Countable := by
        intro h
        apply unc
        apply h.mono
        intro r hr
        obtain ⟨p,ph,rp,_⟩:=read_between ({r} : Set (ℕ→Bool)) (countable_singleton _) (singleton_subset_iff.mpr hr)
        exact mem_iUnion.mpr ⟨⟨p,ph⟩,rp (mem_singleton _)⟩
      obtain ⟨p,q,hn₁,hn₂⟩:=Borel_rosters_uncountable_incomparable
        (fun p : H=> F.read p.val) (F.measurable_read.comp measurable_subtype_coe) un
      exact (chain p.val p.2 q.val q.2).elim hn₁ hn₂
  obtain ⟨p,ph,hp₁,hp₂⟩:=read_between X.possible cnt (Subset.rfl)
  have hp : range (F.read p)=X.possible := le_antisymm hp₂ hp₁
  let S : Set ValueList := {z | range z=range (F.read p)}
  have exactTest : ∀ x,(groundRangeTest (F.read p)).eval x↔x∈S :=
    groundRangeTest_read (F.read p)
  have mS : MeasurableSet S := by
    have eq : S={x | (groundRangeTest (F.read p)).eval x} := by ext x; exact (exactTest x).symm
    exact eq.symm ▸ (groundRangeTest (F.read p)).eval_borel
  have pin : ForcesBorel W S := (forcesBorel_code_value _ exactTest).mpr
    (groundRangeTest_value_top W (F.read p) hLocal hAll hp)
  exact ⟨p,ph,(F.forces_iff V mS).mp pin⟩

end
end InvariantsUniversality.HomogeneousHost

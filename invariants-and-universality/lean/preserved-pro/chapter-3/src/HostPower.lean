import IUGregoryActualPrintedFirstJumpLiteralScope

namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory
open InvariantsUniversality.GregoryFragment InvariantsUniversality.GregoryPairs
open scoped Classical

universe u
variable {X : Type u}

/-- Coordinatewise comparison of countable sequences. -/
def hostPower (F : Setoid X) : Setoid (ℕ → X) where
  r x y := ∀ n, F.r (x n) (y n)
  iseqv := ⟨fun x i => F.refl (x i),fun h i => F.symm (h i),
    fun h k i => F.trans (h i) (k i)⟩

variable [MeasurableSpace X]

theorem power_borel (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2}) :
    MeasurableSet {p : (ℕ → X) × (ℕ → X) | (hostPower F).r p.1 p.2} := by
  change MeasurableSet {p : (ℕ → X) × (ℕ → X) | ∀ i, F.r (p.1 i) (p.2 i)}
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  have m : Measurable (fun p : (ℕ → X) × (ℕ → X) => (p.1 i,p.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  exact mF.preimage m

/-- A vertex in the combined range carries its exact coordinate tag. -/
theorem power_below (F : Setoid X) (below : PrintedInjectiveFirstJumpReduction F) :
    PrintedInjectiveFirstJumpReduction (hostPower F) := by
  obtain ⟨g,mg,red⟩ := below
  obtain ⟨tag,mtag,inj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated
    (ℕ × Cantor)
  obtain ⟨e,onto⟩ := exists_surjective_nat (ℕ × ℕ)
  let f (x : ℕ → X) (k : ℕ) := tag ((e k).1, (g (x (e k).1)).val (e k).2)
  have mf : Measurable f := by
    refine measurable_pi_iff.mpr fun k => ?_
    have mv : Measurable (fun x : ℕ → X => (g (x (e k).1)).val (e k).2) :=
      (measurable_pi_apply (e k).2).comp
        (measurable_subtype_coe.comp (mg.comp (measurable_pi_apply (e k).1)))
    exact mtag.comp ((measurable_const (a := (e k).1)).prodMk mv)
  have atTag (x : ℕ → X) (i : ℕ) (c : Cantor) :
      tag (i,c) ∈ range (f x) ↔ c ∈ range (g (x i)).val := by
    constructor
    · rintro ⟨k,hk⟩
      have eq : ((e k).1,(g (x (e k).1)).val (e k).2) = (i,c) := inj hk
      obtain ⟨hi,hc⟩ := Prod.mk.inj eq
      subst i
      exact ⟨(e k).2,hc⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨k,hk⟩ := onto (i,j)
      exact ⟨k,by simp [f,hk]⟩
  refine ⟨firstJumpEncode ∘ f,firstJumpEncode_measurable.comp mf,?_⟩
  intro x y
  refine Iff.trans ?_ (firstJumpEncode_exact (f x) (f y)).symm
  change (∀ i, F.r (x i) (y i)) ↔ range (f x) = range (f y)
  constructor
  · intro h
    have sub (v w : ℕ → X) (hw : ∀ i, F.r (v i) (w i)) : range (f v) ⊆ range (f w) := by
      rintro _ ⟨k,rfl⟩
      apply (atTag w (e k).1 ((g (v (e k).1)).val (e k).2)).mpr
      rw [← (red _ _).mp (hw (e k).1)]
      exact mem_range_self _
    exact Subset.antisymm (sub x y h) (sub y x (fun i => F.symm (h i)))
  · intro h i
    apply (red _ _).mpr
    ext c
    rw [← atTag,← atTag,h]

variable [StandardBorelSpace X]

/-- Push the two independent evaluations of the sequence through the same
coordinate projection, pin that coordinate, then pull back its ground test. -/
private theorem coordinate_pin (F : Setoid X)
    (mF : MeasurableSet {p : X × X | F.r p.1 p.2}) (pin : PrintedFirstJumpGroundPinned F)
    (D : HostBorelCoding (ℕ → X))
    {B Q : Type} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra Q] [Nontrivial B]
    (P : IndependentBooleanProduct B B Q) (V : ℕ → ℕ → B)
    (inHost : ForcesBorel V (D.code '' univ))
    (coherent : ForcesBorel (pairedName P V V)
      {z | (hostPower F).r (D.back (evenRead z)) (D.back (oddRead z))}) (i : ℕ) :
    ∃ x, ForcesBorel V {z | F.r (D.back z i) x} := by
  let _ : Nonempty X := ⟨D.back (fun _ _ => false) i⟩
  let C := HostBorelCoding.make X
  let t (z : ValueList) := D.back z i
  have mt : Measurable t := (measurable_pi_apply i).comp D.backBorel
  obtain ⟨G,read⟩ := exists_BorelReadBank (C.embedding.measurable.comp mt)
  have back (z : ValueList) : C.back (G.read z) = t z := by
    rw [read]
    exact C.back_code _
  let W := G.onName V
  have inside : ForcesBorel W (C.code '' univ) := by
    apply (G.forces_iff V (C.code_image_borel MeasurableSet.univ)).mpr
    apply inHost.monotone (G.measurable_read (C.code_image_borel MeasurableSet.univ))
    intro z _
    exact ⟨t z,mem_univ _,(congrFun read z).symm⟩
  let S : Set ValueList := {z | F.r (C.back (evenRead z)) (C.back (oddRead z))}
  have mS : MeasurableSet S := mF.preimage
    ((C.backBorel.comp measurable_evenRead).prodMk (C.backBorel.comp measurable_oddRead))
  have same : ForcesBorel (pairedName P W W) S := by
    rw [← G.paired_value G P V V]
    apply ((G.paired G).forces_iff (pairedName P V V) mS).mpr
    apply coherent.monotone ((G.paired G).measurable_read mS)
    intro z hz
    change F.r (C.back (((G.paired G).read z) ∘ fun j => 2*j))
      (C.back (((G.paired G).read z) ∘ fun j => 2*j+1))
    rw [G.paired_read_even,G.paired_read_odd,back,back]
    exact hz i
  obtain ⟨x,_,hx⟩ := pin C B Q P W inside same
  let T : Set ValueList := {z | F.r (C.back z) x}
  have mT : MeasurableSet T := mF.preimage (C.backBorel.prodMk measurable_const)
  have pull := (G.forces_iff V mT).mp hx
  have eq : G.read ⁻¹' T = {z | F.r (D.back z i) x} := by
    ext z
    change F.r (C.back (G.read z)) x ↔ F.r (t z) x
    rw [back]
  exact ⟨x,eq ▸ pull⟩

/-- Countably many ground pins give one ground sequence in the original
Borel coding. Independence is tested on the original product throughout. -/
theorem power_pin (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (pin : PrintedFirstJumpGroundPinned F) : PrintedFirstJumpGroundPinned (hostPower F) := by
  intro D B Q _ _ _ P V inside coherent
  choose x hx using coordinate_pin F mF pin D P V inside coherent
  refine ⟨x,mem_univ _,?_⟩
  change ForcesBorel V {z | ∀ i, F.r (D.back z i) (x i)}
  rw [ofPred_forall]
  exact ForcesBorel.iInter _ hx

end InvariantsUniversality.HomogeneousHost

#print axioms InvariantsUniversality.HomogeneousHost.power_borel
#print axioms InvariantsUniversality.HomogeneousHost.power_below
#print axioms InvariantsUniversality.HomogeneousHost.power_pin

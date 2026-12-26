import IU1075Transport
import IU1075Doors
import IU1075FiniteRows

/-! Invariants and Universality, §10.7.5, new:dec:amenable. -/
namespace IU1075
open MeasureTheory MulAction Set Function
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open Source
open scoped IU1075.Source

variable {G Q X : Type} [Group G] [Group Q] [Countable G] [Countable Q]
  [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X] [MeasurableConstSMul G X]
  (π : G →* Q) (onto : Surjective π) (amen : Amenable π.ker)
include onto amen

theorem exclude_slice (r : Cantor) (F : Subgroup Q)
    (ne : ¬∃ φ : (Bank.F₂ ⧸ Bank.bank r) →* IUPostPopa.D₀ F, Injective φ)
    (f : Cantor → X) (mf : Measurable f)
    (fib : ∀ y, {x | f x = y}.Countable)
    (h : ∀ᵐ u ∂fairHaar, projected π (f u) ∈ orbit Q F)
    (act : ∀ (g : Λ r) u, f (bits r g u) ∈ orbit G (f u)) : False := by
  let b := f ∘ tape r
  have mb := mf.comp (tape_mp r).measurable
  have cf (y : X) : {x | b x = y}.Countable := (fib y).preimage (tape_injective r)
  have mov (g : Λ r) (x : Ω r) : b (g • x) ∈ orbit G (b x) := by
    simp only [b,comp_apply,tape_action]
    exact act _ _
  obtain ⟨U,p,mU,hU,inv,mp,cp,hp,mv⟩ := section_over_orbit π F onto (law r) b mb cf mov
    ((tape_mp r).quasiMeasurePreserving.ae h)
  obtain ⟨c,mc,cc,hc⟩ := graph_read π F U mU inv p mp hp mv
  obtain ⟨S,_,ρ,f',_,mS,hS,_,free,_,_,_,mf',_,fib',_,transfer,
      T,_,keep,ht,_,_,R,mR,_,sym,tr,fin,inc,cover⟩ :=
    movers_to_exhaustion r π onto amen F U mU hU inv p (mp.comp measurable_subtype_coe)
      cp hp c mc cc hc
  obtain ⟨g,A,ker,disj,send⟩ := three_sets r ρ ne
  refine Anchor.obstruction (law r) g A disj send S mS hS free f' mf' fib' R
    mR sym tr fin inc ?_
  intro i
  filter_upwards [hS,ht] with x hx tx
  have hy : g i • x ∈ orbit ρ.ker x :=
    mem_orbit_iff.mpr ⟨⟨g i,MonoidHom.mem_ker.mpr (ker i)⟩,rfl⟩
  have o := (transfer x hx _ hy).2
  apply (cover _ _).mpr
  refine ⟨tx,?_,o⟩
  obtain ⟨a,ha⟩ := mem_orbit_iff.mp o
  rw [←ha]
  exact keep a _ tx

theorem forward (f : Cantor → X) (mf : Measurable f)
    (hom : ∀ x y, actualTapeDegreeSame x y → f x ∈ orbit G (f y))
    (thin : ThinOnCone f) : ThinOnCone (fun x => (stabilizer G (f x)).map π) := by
  by_contra hs
  obtain ⟨a,ha⟩ := counterexample_slices π mf hom thin hs
  obtain ⟨r,ne,_,_,m,cf,h,k⟩ := ha a (actualTapeDegreeSame_equivalence.refl a).1
  exact exclude_slice π onto amen r (projected π (f a)) ne _ m cf h k

theorem thin_iff (f : Cantor → X) (mf : Measurable f)
    (hom : ∀ x y, actualTapeDegreeSame x y → f x ∈ orbit G (f y)) :
    ThinOnCone f ↔ ThinOnCone (fun x => (stabilizer G (f x)).map π) :=
  ⟨forward π onto amen f mf hom,thin_of_projected π⟩

theorem weak_iff : WeakActionUniversal G ↔ WeakActionUniversal Q :=
  weak_iff_of_forward π onto (fun _ _ _ _ _ => forward π onto amen)

/-- Both assertions of the printed theorem, with the same quotient and kernel. -/
theorem printed_10_7_5 :
    (∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
        [MulAction G X] [MeasurableConstSMul G X] (f : Cantor → X),
      Measurable f → (∀ x y, actualTapeDegreeSame x y → f x ∈ orbit G (f y)) →
      (ThinOnCone f ↔ ThinOnCone (fun x => (stabilizer G (f x)).map π))) ∧
    (WeakActionUniversal G ↔ WeakActionUniversal Q) :=
  ⟨fun _ _ _ _ _ => thin_iff π onto amen,weak_iff π onto amen⟩

end IU1075

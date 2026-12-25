import IUGregoryActualBorelHostPinPull

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open InvariantsUniversality.HomogeneousHost
open scoped Classical
universe u b q

/-- One original host code and one actual Borel read bank. The reverse
decoding used by the read bank is the fixed inverse of that exact host
coding; defaulting outside the image does not change the host. -/
theorem originalClassifier_exact_read_banks {X : Type u} [MeasurableSpace X]
    (C : HostBorelCoding X) (H : Set X) (hH : MeasurableSet H)
    (g : X→ValueList) (mg : Measurable g) :
    ∃ (cH : EnumerationTest) (L : BorelReadBank),
      (∀ a,cH.eval a↔a∈C.code '' H) ∧ ∀ a,L.read a=g (C.back a) := by
  obtain ⟨cH,hcH⟩ := EnumerationTest.exists_code_of_borel (C.code_image_borel hH)
  obtain ⟨L,hL⟩ := exists_BorelReadBank (mg.comp C.backBorel)
  exact ⟨cH,L,fun a=>(Set.ext_iff.mp hcH a).symm,fun a=>congrFun hL a⟩

/-- Ground pinning read on one fixed host and its literal row bank.
Two names are forced to have the same actual range, not the same
sequence. Returned points remain in the actual original host. -/
def BooleanCodeRangePinnedOn {B : Type b} {Q : Type q}
    [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra Q]
    (P : IndependentBooleanProduct B B Q) (L : BorelReadBank) (H : Set ValueList) : Prop :=
  ∀ V : ℕ→ℕ→B,ForcesBorel V H →
    ForcesBorel (pairedName P V V)
      {z | range (L.read (evenRead z))=range (L.read (oddRead z))} →
    ∃ a∈H,ForcesBorel V {z | range (L.read z)=range (L.read a)}

/-- Fixed-code pinning is the original ground condition evaluated
through the actual measurable classifier. The same two original
names and the same complete Boolean product are used on both sides. -/
theorem originalHostPin_transports_to_classifier_codes
    {X : Type u} [MeasurableSpace X] {B : Type b} {Q : Type q}
    [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra Q]
    (C : HostBorelCoding X) (P : IndependentBooleanProduct B B Q)
    (E : X→X→Prop) (H : Set X) (g : X→ValueList)
    (red : ∀ x y,E x y↔range (g x)=range (g y))
    (cH : EnumerationTest) (L : BorelReadBank)
    (hH : ∀ z,cH.eval z↔z∈C.code '' H)
    (hL : ∀ z,L.read z=g (C.back z))
    (pin : HostBooleanPinnedOn C P E H) :
    BooleanCodeRangePinnedOn P L {z | cH.eval z} := by
  intro V inHost coherent
  have hostEq : {z | cH.eval z}=C.code '' H := Set.ext hH
  have coEq : {z | range (L.read (evenRead z))=range (L.read (oddRead z))} =
      {z | E (C.back (evenRead z)) (C.back (oddRead z))} := by
    ext z
    change (range (L.read (evenRead z))=range (L.read (oddRead z))) ↔ _
    rw [hL (evenRead z),hL (oddRead z)]
    exact (red _ _).symm
  obtain ⟨p,hp,ground⟩ := pin V (hostEq ▸ inHost) (coEq ▸ coherent)
  have rev : {z | E (C.back z) p}={z | range (L.read z)=range (L.read (C.code p))} := by
    ext z
    change E (C.back z) p ↔ range (L.read z)=range (L.read (C.code p))
    rw [hL z,hL (C.code p),C.back_code]
    exact red _ _
  exact ⟨C.code p,(hH _).mpr ⟨p,hp,rfl⟩,rev ▸ ground⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.originalClassifier_exact_read_banks
#print axioms InvariantsUniversality.GregoryFragment.originalHostPin_transports_to_classifier_codes

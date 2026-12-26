import IU822FairContent

namespace IU822Internal.Fair
open FirstOrder FirstOrder.Language DiagProb Budget
universe u
variable {M : Type u} [L.Structure M]

/-- The tree scores give the content used in the extension to Borel sets.
Fractions are represented by numerator and denominator, so equality of
their values gives both directions of the order on Q. -/
theorem finite_content (h : M ⊨ zf) : FiniteContent h := by
  constructor
  · intro q C hc
    obtain ⟨a, b, hm⟩ := mass_exists h hc
    exact ⟨ratOf h (hm.typed h).1, hm⟩
  · intro o ho
    exact mass_empty h ho
  · intro X Y Z x y z hx hy hz hd hu
    have he := mass.add_union (a := x.a) (b := x.b) (c := y.a) (d := y.b)
      (e := z.a) (f := z.b) hx hy hz hd hu
    exact ⟨(Q.le_iff _ _).mpr he.le, (Q.le_iff _ _).mpr he.ge⟩

theorem wt_full (h : M ⊨ zf) {C : M} (hC : ∀ r, mem r C ↔ binary r) :
    wt C (1 : Q h) := by
  have hz := Num.is_zero h
  obtain ⟨r, hr, _⟩ := zf_zeroBinary h hz
  have hc : cylinder C r (0 : Num h).val := (cylinder_zero_iff hz).mpr hC
  obtain ⟨d, hd⟩ := twoPower_exists h (0 : Num h).ok
  obtain ⟨_, _, _, _, _, z, o, _, gf, hz', ho, h0, hd', _⟩ := id hd
  have ez := zf_zero_unique h hz' hz
  subst z
  have eo : o = (1 : Num h).val := zf_succ_unique h ho (0 : Num h).is_next
  have ed := (app_unique gf hd' h0).trans eo
  subst d
  exact mass_cylinder h hr (0 : Num h).ok hc hd

end IU822Internal.Fair

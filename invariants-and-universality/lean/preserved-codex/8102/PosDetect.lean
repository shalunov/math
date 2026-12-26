import PosHead

open Set
open scoped symmDiff
namespace FD

variable {X : ℕ → Type} [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    {D : Small X} {E : ∀ i, Setoid (X i)} {h : ℕ}
    {S R P : Set (Q E univ)} {H K : Set (Q E (Iio h))}

/-- At a putative common head the very same tail can avoid both sets of failures. -/
theorem Side.disjoint (s : Side D E h S H R) (t : Side D E h Sᶜ K P) : Disjoint H K := by
  apply disjoint_left.mpr
  intro v hv hv'
  obtain ⟨r,rfl⟩ := q_onto E v
  apply D.proper (Ici h)
  apply D.mono _ (D.pair (s.fixed r) (t.fixed r))
  intro z _
  let u := q E ((splitAtN X h).symm (r,z))
  have he : proj E h u = q E r :=
    congrArg (q E) (congrArg Prod.fst ((splitAtN X h).apply_symm_apply (r,z)))
  by_cases a : u ∈ R
  · exact Or.inl a
  by_cases c : u ∈ P
  · exact Or.inr c
  exact (t.sound u c (he.symm ▸ hv') (s.sound u a (he.symm ▸ hv))).elim

theorem Side.exception (s : Side D E h S H R) (t : Side D E h Sᶜ K P) :
    Cyl D E (proj E h ⁻¹' (H ∪ K)ᶜ) := by
  have hb : MeasurableSet (q E ⁻¹' (H ∪ K)ᶜ) := (s.borel.union t.borel).compl
  refine ⟨h,_,hb,(cyl_test D h hb).mp ?_,rfl⟩
  apply D.mono _ (D.pair s.misses t.misses)
  intro x hx
  by_cases a : q E x ∈ S
  · exact Or.inl ⟨a,fun e => hx (Or.inl e)⟩
  · exact Or.inr ⟨a,fun e => hx (Or.inr e)⟩

theorem Side.cover (s : Side D E h S H R) (t : Side D E h Sᶜ K P) :
    Cover D E (S ∆ (proj E h ⁻¹' H)) := by
  apply ((s.errors.union t.errors).union (s.exception t).cover).mono
  intro u hu
  rcases mem_symmDiff.mp hu with ⟨a,b⟩|⟨a,b⟩
  · by_cases e : proj E h u ∈ K
    · by_cases p : u ∈ P
      · exact Or.inl (Or.inr p)
      exact (t.sound u p e a).elim
    · exact Or.inr (fun d => d.elim b e)
  · by_cases r : u ∈ R
    · exact Or.inl (Or.inl r)
    exact (b (s.sound u r a)).elim

theorem Side.null (s : Side D E h S H R) (z : D.N univ (q E ⁻¹' S)) :
    D.N (Iio h) (q E ⁻¹' H) := by
  apply (cyl_test D h s.borel).mp
  apply D.mono _ (D.pair z s.errors.small)
  intro x hx
  by_cases e : q E x ∈ R
  · exact Or.inr e
  · exact Or.inl (s.sound _ e hx)

def Detected (D : Small X) (E : ∀ i, Setoid (X i)) (h : ℕ) (S : Set (Q E univ)) :=
  ∃ H : Set (Q E (Iio h)), MeasurableSet (q E ⁻¹' H) ∧
    Cover D E (S ∆ (proj E h ⁻¹' H)) ∧
    (D.N univ (q E ⁻¹' S) → D.N (Iio h) (q E ⁻¹' H))

theorem Detected.null_cover (d : Detected D E h S) (z : D.N univ (q E ⁻¹' S)) :
    Cover D E S := by
  obtain ⟨H,hb,hc,hn⟩ := d
  have c : Cyl D E (proj E h ⁻¹' H) := ⟨h,H,hb,hn z,rfl⟩
  apply (hc.union c.cover).mono
  intro u hu
  by_cases a : u ∈ proj E h ⁻¹' H
  · exact Or.inr a
  · exact Or.inl (mem_symmDiff.mpr (Or.inl ⟨hu,a⟩))

variable [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)]

theorem detect (b : CBE E) (er : ∀ i ≥ h, Erg D E {i})
    (hs : Inner D (q E ⁻¹' S)) (ht : Inner D (q E ⁻¹' Sᶜ)) :
    Detected D E h S ∧ ∃ H K R P, Side D E h S H R ∧ Side D E h Sᶜ K P ∧ Disjoint H K := by
  obtain ⟨H,R,s⟩ := head_side b er hs
  obtain ⟨K,P,t⟩ := head_side b er ht
  exact ⟨⟨H,s.borel,s.cover t,s.null⟩, H,K,R,P,s,t,s.disjoint t⟩

#print axioms Side.disjoint
#print axioms Side.exception
#print axioms Side.cover
#print axioms Side.null
#print axioms Detected.null_cover
#print axioms detect
end FD

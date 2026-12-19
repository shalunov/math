module
public import Rank12
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Path.Relative

variable {n k r : ℕ} {U V : Set (Point n)} {o : Point n} {f : (Coord n → ℂ) → ℂ}
  {S : Rows r n} {D : Rows n r} {A : Rows k n} {u : Vec k}

theorem clear_restore (D : Rows n r) (b : Vec n) (hf : Poly f) :
    RegularFn (fun p => f (coords (restore D b p))) := by
  let t (x : Coord n → ℂ) : Coord n → ℂ := Sum.elim
    (fun i => b i + x (.inl i)) (fun i => expo b i * x (.inr i))
  have ht : ∀ j, Poly (fun x => t x j) := by
    rintro (i|i)
    · exact (Poly.c _).add (Poly.x _)
    exact (Poly.c _).mul (Poly.x _)
  obtain ⟨g,h,hg,hh,he⟩ := clear_pair D (hf.comp t ht)
  refine ⟨g,h,hg,hh,fun p hp => ?_⟩
  have e : coords (restore D b p) = t (coords (pairMap D p)) := by
    funext i
    cases i <;> rfl
  simp only [e]
  exact he p hp

theorem Split.inside (h : Split U o S D) (hc : ClosedG U) (hf : Frozen U o)
    {p : Point r} (hp : p ∈ imageClosure U S) :
    restore D (offset S D o) p ∈ U := by
  apply hc.2
  · exact fun i => mul_ne_zero (expo_torus _ i) (mon_torus D hp.1 i)
  intro g hg hz
  obtain ⟨v,w,hv,_,eq⟩ := clear_restore D (offset S D o) hg
  have e : v (coords p) = 0 := by
    apply hp.2 v hv
    intro x hx
    simp only [← (eq (pairMap S x) (mon_torus S (hc.1 x hx))).2,h.inverse hc hf x hx,hz x hx,zero_mul]
  exact (mul_eq_zero.mp ((eq p hp.1).2.trans e)).resolve_right (eq p hp.1).1

theorem Split.principal_open (h : Split U o S D) (hc : ClosedG U) (hf : Frozen U o)
    (hs : U ⊆ above V A (graph u)) (hp : Poly f) (hne : ∃ p ∈ U, f (coords p) ≠ 0) :
    ∃ g, Principal (imageClosure U S) (fun p =>
      restore D (offset S D o) p ∈ above V A (graph u) ∧
      f (coords (restore D (offset S D o) p)) ≠ 0) g := by
  obtain ⟨v,w,hv,_,eq⟩ := clear_restore D (offset S D o) hp
  obtain ⟨x,hx,hn⟩ := hne
  refine ⟨v,hv,⟨_,map_into hc S hx,?_⟩,?_⟩
  · have e := eq (pairMap S x) (mon_torus S (hc.1 x hx))
    simp only [← e.2,h.inverse hc hf x hx]
    exact mul_ne_zero hn e.1
  intro p hmem hvp
  refine ⟨hs (h.inside hc hf hmem),?_⟩
  exact left_ne_zero_of_mul (fun e => hvp ((eq p hmem.1).2.symm.trans e))

/-- An original-coordinate component in the specialized fiber. There is no
    choice of quotient coordinates, transformed open or graph point in the data. -/
def Component (V : Set (Point n)) (A : Rows k n) (f : (Coord n → ℂ) → ℂ) (u : Vec k) :=
  ∃ (U : Set (Point n)) (o : Point n), o ∈ U ∧ U ⊆ above V A (graph u) ∧
    ClosedG U ∧ Irred U ∧ AddDim U 1 ∧
    AtLeast U coords (width U o) ∧ ¬AtLeast U coords (width U o + 1) ∧
    Frozen U o ∧ (2 ≤ width U o → NoExtra U o) ∧ (∃ p ∈ U, f (coords p) ≠ 0)

theorem to_factor (hs : Sat A) (hf : Poly f) (h : Component V A f u) : Factor V A f u := by
  obtain ⟨U,o,ho,hsub,hc,hi,ha,hlo,hup,hfr,hn,hne⟩ := h
  obtain ⟨S,D,h⟩ := split U o
  have he : A*D = 0 := h.kernel ho (u := u)
    (fun p hp => congrArg Prod.fst (hsub hp).2)
  refine ⟨width U o,h.pos ha,h.dim_le hs he,imageClosure U S,image_closed U S,
    image_irred hc hi S,h.fold hc hi hfr hlo hup,h.additive hc hi hfr ha,
    fun hr => h.free ho hc (hn hr),D,offset S D o,?_⟩
  exact h.principal_open hc hfr hsub hf hne

end EAC.ResultI.Count.HP.Path.Relative
end

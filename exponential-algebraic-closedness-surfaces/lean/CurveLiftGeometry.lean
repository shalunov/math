module
public import Basics

@[expose] public section
noncomputable section
namespace EAC.CurveLift

variable {n : ℕ}

def base (s : Point (n + 1)) : Point n :=
  (Fin.tail s.1, Fin.tail s.2)

def liftPoint (f : (Coord n → ℂ) → ℂ) (p : Point n) (t : ℂ) : Point (n + 1) :=
  (Fin.cons t p.1, Fin.cons (t * f (coords p)) p.2)

def variety (V : Set (Point n)) (f : (Coord n → ℂ) → ℂ) : Set (Point (n + 1)) :=
  {s | base s ∈ V ∧ Torus s.2 ∧ s.2 0 = s.1 0 * f (coords (base s))}

@[simp] theorem base_liftPoint (f : (Coord n → ℂ) → ℂ) (p : Point n) (t : ℂ) :
    base (liftPoint f p t) = p := by
  simp [base, liftPoint]

variable {V : Set (Point n)} {f : (Coord n → ℂ) → ℂ}

theorem lift_mem {p : Point n} {t : ℂ}
    (hc : ClosedG V) (hp : p ∈ V) (ht : t ≠ 0) (hn : f (coords p) ≠ 0) :
    liftPoint f p t ∈ variety V f := by
  refine ⟨by simpa using hp, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [liftPoint] using mul_ne_zero ht hn
    · simpa [liftPoint] using hc.1 p hp j
  · simp [liftPoint, base]

/-- Recover the lift parameter and its base from a point of the lifted variety. -/
theorem parametrization {s : Point (n + 1)} (hs : s ∈ variety V f) :
    liftPoint f (base s) (s.1 0) = s := by
  apply Prod.ext
  · exact Fin.cons_self_tail _
  · change Fin.cons (s.1 0 * f (coords (base s))) (Fin.tail s.2) = s.2
    rw [← hs.2.2, Fin.cons_self_tail]

private def oldIndex : Coord n → Coord (n + 1) :=
  Sum.map Fin.succ Fin.succ

private theorem base_coords (s : Point (n + 1)) :
    (fun i => coords s (oldIndex i)) = coords (base s) := by
  funext i
  cases i <;> rfl

theorem closed (hc : ClosedG V) (hf : Poly f) : ClosedG (variety V f) := by
  refine ⟨fun _ hs => hs.2.1, ?_⟩
  intro s ht h
  let drop := fun (z : Coord (n + 1) → ℂ) (i : Coord n) => z (oldIndex i)
  have spec (p : Point (n + 1)) : drop (coords p) = coords (base p) := base_coords p
  have test : ∀ i, Poly (fun z => drop z i) := fun i => Poly.x (oldIndex i)
  refine ⟨hc.2 (base s) (fun i => ht i.succ) ?_, ht, ?_⟩
  · intro g hg hz
    rw [← spec]
    apply h _ (hg.comp drop test)
    intro p hp
    rw [spec]
    exact hz (base p) hp.1
  · apply sub_eq_zero.mp
    rw [← spec]
    exact h _ ((Poly.x (Sum.inr 0)).sub ((Poly.x (Sum.inl 0)).mul (hf.comp drop test))) (by
      intro p hp
      change p.2 0 - p.1 0 * f (drop (coords p)) = 0
      rw [spec, hp.2.2, sub_self])

private def liftCoords (f : (Coord n → ℂ) → ℂ) (z : Coord n → ℂ) (t : ℂ) :
    Coord (n + 1) → ℂ :=
  Sum.elim (Fin.cons t (fun i => z (.inl i))) (Fin.cons (t * f z) (fun i => z (.inr i)))

private theorem coord_poly (hf : Poly f) (t : ℂ) (i : Coord (n + 1)) :
    Poly (fun z => liftCoords f z t i) := by
  rcases i with i | i <;> refine Fin.cases ?_ (fun j => ?_) i
  · simpa [liftCoords] using (Poly.c (ι := Coord n) t)
  · simpa [liftCoords] using (Poly.x (ι := Coord n) (.inl j))
  · simpa [liftCoords] using (Poly.c t).mul hf
  · simpa [liftCoords] using (Poly.x (ι := Coord n) (.inr j))

private theorem coord_up (f : (Coord n → ℂ) → ℂ) (p : Point n) (i : Coord (n + 1)) :
    UP (fun t => coords (liftPoint f p t) i) := by
  rcases i with i | i <;> refine Fin.cases ?_ (fun j => ?_) i
  · simpa [coords, liftPoint] using UP.x
  · simpa [coords, liftPoint] using UP.c (p.1 j)
  · simpa [coords, liftPoint] using UP.x.mul (UP.c (f (coords p)))
  · simpa [coords, liftPoint] using UP.c (p.2 j)

theorem irred (hc : ClosedG V) (hi : Irred V) (hf : Poly f)
    (hn : ∃ p ∈ V, f (coords p) ≠ 0) : Irred (variety V f) := by
  obtain ⟨p, hp, hfp⟩ := hn
  refine ⟨⟨_, lift_mem hc hp one_ne_zero hfp⟩, ?_⟩
  intro g h hg hh hz
  have fiber (a : Point n) (ha : a ∈ V) (hfa : f (coords a) ≠ 0) :
      (∀ t, g (coords (liftPoint f a t)) = 0) ∨
        (∀ t, h (coords (liftPoint f a t)) = 0) := by
    have ug := hg.path _ (coord_up f a)
    have uh := hh.path _ (coord_up f a)
    exact ug.product_zero uh ((ug.mul uh).cofinite (Set.finite_singleton (0 : ℂ))
      fun t ht => hz _ (lift_mem hc ha ht hfa))
  by_cases allg : ∀ s ∈ variety V f, g (coords s) = 0
  · exact Or.inl allg
  right
  push Not at allg
  obtain ⟨a, ha, hga⟩ := allg
  intro b hb
  let ta := a.1 0
  let tb := b.1 0
  let G := fun z => f z * g (liftCoords f z ta)
  let H := fun z => h (liftCoords f z tb)
  have pg : Poly G := hf.mul (hg.comp _ (coord_poly hf ta))
  have ph : Poly H := hh.comp _ (coord_poly hf tb)
  have prod (v : Point n) (hv : v ∈ V) : G (coords v) * H (coords v) = 0 := by
    change (f (coords v) * g (coords (liftPoint f v ta))) * h (coords (liftPoint f v tb)) = 0
    by_cases hn' : f (coords v) = 0
    · rw [hn', zero_mul, zero_mul]
    rcases fiber v hv hn' with zero | zero
    · rw [zero ta, mul_zero, zero_mul]
    · rw [zero tb, mul_zero]
  have gn : G (coords (base a)) ≠ 0 := by
    have an := ha.2.1 0
    rw [ha.2.2] at an
    apply mul_ne_zero (right_ne_zero_of_mul an)
    change g (coords (liftPoint f (base a) (a.1 0))) ≠ 0
    rwa [parametrization ha]
  have hz' := ((hi.2 G H pg ph prod).resolve_left (fun e => gn (e (base a) ha.1))) (base b) hb.1
  change h (coords (liftPoint f (base b) (b.1 0))) = 0 at hz'
  rwa [parametrization hb] at hz'

end EAC.CurveLift
end
end

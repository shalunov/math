import JoinDraw

open Equiv Set MeasureTheory MeasureTheory.Measure
open InvariantsUniversality.LeastSupports.GoodPrefix RMatching.Converse
namespace RMatching.Lifting

variable {I J : Type*} {H : Subgroup (Perm J)}

theorem select_noise {p : I → J} (hp : Function.Injective p) :
    MeasurePreserving (fun r : J → Tape => r ∘ p) (noise J) (noise I) :=
  ⟨measurable_pi_iff.mpr fun i => measurable_pi_apply (p i),
    map_infinitePi_infinitePi_of_inj (P := fun _ : J => fair) hp⟩

theorem selected_full (b : J → Tape)
    (hb : ∀ h : H, ∀ j, degree (b (h.val j)) = degree (b j))
    {p : I → J} (hp : Function.Injective p) {T : Set (I → D)}
    (full : ∀ᵐ s ∂noise I, draw (b ∘ p) s ∈ T) (h : H) :
    ∀ᵐ r ∂noise J, draw b r ∘ (h.val ∘ p) ∈ T := by
  have law := select_noise (h.val.injective.comp hp)
  refine (law.quasiMeasurePreserving.ae full).mono fun r hr => ?_
  have he : draw b r ∘ (h.val ∘ p) = draw (b ∘ p) (r ∘ (h.val ∘ p)) := by
    funext i
    simp only [Function.comp_apply, draw, join_degree, hb h]
  rwa [he]

variable [TopologicalSpace J] [DiscreteTopology J]

theorem placements_finite [Finite I] (c : CompactTarget H) (p : I → J) :
    (range fun h : H => h.val ∘ p).Finite := by
  refine (Set.Finite.pi' (fun i : I => orbit_finite c (p i))).subset ?_
  rintro _ ⟨h, rfl⟩ i
  exact ⟨h, rfl⟩

theorem lift_test [Finite I] (c : CompactTarget H) (b : J → Tape)
    (hb : ∀ h : H, ∀ j, degree (b (h.val j)) = degree (b j))
    {p : I → J} (hp : Function.Injective p) {T : Set (I → D)}
    (full : ∀ᵐ s ∂noise I, draw (b ∘ p) s ∈ T) :
    ∀ᵐ r ∂noise J, ∀ y : J → D, orb H y = raw H b r → y ∘ p ∈ T := by
  have all : ∀ᵐ r ∂noise J, ∀ f ∈ range (fun h : H => h.val ∘ p), draw b r ∘ f ∈ T := by
    refine (ae_ball_iff (placements_finite c p).countable).mpr ?_
    rintro _ ⟨h, rfl⟩
    exact selected_full b hb hp full h
  refine all.mono fun r hr y hy => ?_
  have same : Same H y (draw b r) := Quotient.exact hy
  obtain ⟨h, he⟩ := same
  have eq : draw b r ∘ (h.val ∘ p) = y ∘ p := funext fun i => he (p i)
  rw [← eq]
  exact hr _ ⟨h, rfl⟩

variable {L : Set J} {A : Set (L → D)}

def allReps (H : Subgroup (Perm J)) (L : Set J) (A : Set (L → D)) : Set (Orbit H D) :=
  {q | ∀ y : J → D, orb H y = q → L.domRestrict y ∈ A}

theorem finite_lift (c : CompactTarget H) (b : J → Tape)
    (hb : ∀ h : H, ∀ j, degree (b (h.val j)) = degree (b j))
    (hL : L.Finite) (full : ∀ᵐ s ∂noise L, draw (L.domRestrict b) s ∈ A) :
    ∀ᵐ r ∂noise J, raw H b r ∈ allReps H L A := by
  let : Finite L := hL
  exact lift_test c b hb (p := (Subtype.val : L → J)) Subtype.val_injective full

theorem prefix_lift (c : CompactTarget H) (b : J → Tape)
    (hb : ∀ h : H, ∀ j, degree (b (h.val j)) = degree (b j))
    (e : ℕ ≃ L)
    (tests : ∃ T : ∀ n : ℕ, Set (Fin (n+1) → D),
      (∀ n, ∀ᵐ s ∂noise (Fin (n+1)), draw (fun i => b (e i.val)) s ∈ T n) ∧
      (⋂ n, {d : ℕ → D | (fun i : Fin (n+1) => d i.val) ∈ T n}) ⊆
        {d | d ∘ e.symm ∈ A}) :
    ∀ᵐ r ∂noise J, raw H b r ∈ allReps H L A := by
  obtain ⟨T, full, sub⟩ := tests
  let p := fun n (i : Fin (n+1)) => (e i.val).val
  have all : ∀ᵐ r ∂noise J, ∀ n, ∀ y : J → D, orb H y = raw H b r → y ∘ p n ∈ T n :=
    ae_all_iff.mpr fun n => lift_test c b hb (p := p n)
      (Subtype.val_injective.comp (e.injective.comp Fin.val_injective)) (full n)
  refine all.mono fun r hr y hy => ?_
  have ha : (L.domRestrict y ∘ e) ∘ e.symm ∈ A :=
    sub (a := L.domRestrict y ∘ e) (mem_iInter.mpr fun n => hr n y hy)
  simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using ha

end RMatching.Lifting

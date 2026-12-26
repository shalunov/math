import IU882Leading
open IU16410 IU823FO Classical
noncomputable section
namespace IU882
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {U K R T L : M.obj}

theorem test_big (u : Ultra M (Q M) U) (k : Ultra M (Q M) K) (r : Ultra M (Q M) R)
    (t : Ultra M (Three M) T)
    (e : ∀ A, M.sub A (Three M) → (M.mem A T ↔ Test M U K R A))
    {p} (d : D (base M) p) :
    Big M T p ↔ Big M U fun x => Big M K fun y => Big M R fun z => p (triple M x y z) := by
  obtain ⟨A,h⟩ := sep (Three M) d
  have a : M.sub A (Three M) := fun _ m => ((h _).mp m).1
  rw [big_congr t (q:=fun x => M.mem x A) (fun _ m => by rw [h,and_iff_right m]),
    t.big_iff a,e _ a]
  exact big_congr u fun _ x => big_congr k fun _ y => big_congr r fun _ z =>
    (h _).trans (and_iff_right (mem3 x y z))

theorem big_degree (l : Ultra M (Deg M) L) (m : Martin M L) (a : Real M) :
    Big M L (Below M (degree a)) :=
  (cone_big l m (dBelow (V.const _) (V.root _))).mpr
    ⟨a,fun x h => (below_iff a x).mpr h⟩

/-- If the product were an image of Martin, its first coordinate,
projected back to Martin, would dominate the input by §8.2.3.
But the second (category) coordinate avoids all outputs on that
countable lower cone, with the first coordinate held fixed. -/
theorem category_obstruction (ad : AD M)
    (l : Ultra M (Deg M) L) (m : Martin M L)
    (u : Ultra M (Q M) U) (p : Projects M (Q M) U (Deg M) L)
    (cat : CategoryQ M K) (kc : Commutes M K) (r : Ultra M (Q M) R)
    (t : Ultra M (Three M) T)
    (e : ∀ A, M.sub A (Three M) → (M.mem A T ↔ Test M U K R A)) :
    ¬ Projects M (Deg M) L (Three M) T := by
  rintro ⟨G,g,a⟩
  obtain ⟨f,b,z⟩ := p
  let D₁ := fun v => read M f (First M v)
  let F := fun x => D₁ (read M G x)
  have hD {Γ : Type u} {A : Ctx M Γ} {x : Γ → M.obj} (hx : V A x) :
      V A (fun i => D₁ (x i)) := (V.const _).rd (vFirst hx)
  have toD (v) (hv : M.mem v (Three M)) : M.mem (D₁ v) (Deg M) := by
    obtain ⟨i,j,k,rfl⟩ := (three_spec _).mp hv
    unfold D₁ triple
    rw [first_ord]
    exact b.2 _ ((q_spec _).mpr ⟨_,rfl⟩)
  have dom := dominates ad F (hD ((V.const G).rd (V.root M)))
    (fun x hx => toD _ (g.2 x hx)) (by
      intro y
      have lo := (big_pull u l b z (dBelow (V.const _) (V.root _))).mp (big_degree l m y)
      have d := dBelow (V.const (degree y)) (hD (V.root M))
      have hi := (test_big u cat.1 r t e d).mpr (u.mono lo fun _ _ v =>
        cat.1.all fun _ _ => r.all fun _ _ => by unfold D₁ triple; rwa [first_ord])
      exact (cone_big l m (dBelow (V.const (degree y)) (hD ((V.const G).rd (V.root M))))).mp
        ((big_pull l t g a d).mp hi))
  let bad := fun v => Hits M G (D₁ v) (mid M v)
  have d : D (base M) bad :=
    dHits G (hD (V.root M)) (vFirst (vSecond (V.root M)))
  obtain ⟨c,hc⟩ := dom
  have full : Big M T bad := by
    apply (big_pull l t g a d).mpr
    apply (cone_big l m (dHits G (hD ((V.const G).rd (V.root M)))
      (vFirst (vSecond ((V.const G).rd (V.root M)))))).mpr
    exact ⟨c,fun x hx => ⟨degree x,hc x hx,rfl⟩⟩
  have empty : Big M T (fun v => ¬ bad v) := by
    apply (test_big u cat.1 r t e d.neg).mpr
    apply u.all
    intro x hx
    apply cat.1.mono (miss cat kc G _ (b.2 _ hx))
    intro y _ h
    apply r.all
    intro v _
    unfold bad D₁ mid triple
    rwa [first_ord,second_ord,first_ord]
  obtain ⟨_,_,q⟩ := t.witness (t.combine full empty (r:=fun _ => False) (fun _ _ h k => k h))
  exact q
end IU882

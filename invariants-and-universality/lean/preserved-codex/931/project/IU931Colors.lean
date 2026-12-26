import IU931Choice
import IU931Forward

/-! Nested choices of colors witnessed by nonmeager sets of transporters. -/
namespace InvariantsUniversality.ProductsAndOrbit931

open Set MeasureTheory BorelCategory

universe u w
variable {G : Type w} [Group G] [MetricSpace G] [PolishSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]

/-- At stage n keep the least color leaving a nonmeager set of possible
transporters. Equal hit tests preserve the whole eligible section, so
any later selection has the same nth color. -/
theorem color_sequence (act : Measurable (fun p : G × X => p.1 • p.2))
    (W : Set G) (mw : MeasurableSet W) (B : Set X) (mb : MeasurableSet B)
    (c : ℕ → X → ℕ) (mc : ∀ n, Measurable (c n)) :
    ∃ z : ℕ → X → X, (∀ n, Measurable (z n)) ∧ (∀ n x, orbitRel G x (z n x)) ∧
      ∀ x, (¬ IsMeagre {g ∈ W | g • x ∈ B}) → ∀ y,
        (∀ A ⊆ B, MeasurableSet A →
          ((¬ IsMeagre {g ∈ W | g • x ∈ A}) ↔ ¬ IsMeagre {g ∈ W | g • y ∈ A})) →
          ∀ n, (z n x ∈ B ∧ move W x (z n x)) ∧ ∀ m ≥ n, c n (z n x) = c n (z m y) := by
  classical
  let hit (x : X) (A : Set X) := ¬ IsMeagre {g ∈ W | g • x ∈ A}
  let agree (x y : X) := ∀ A ⊆ B, MeasurableSet A → (hit x A ↔ hit y A)
  let moves (P : Set (X × X)) := {p : X × G | p.2 ∈ W ∧ (p.1, p.2 • p.1) ∈ P}
  have mm (P : Set (X × X)) (mp : MeasurableSet P) : MeasurableSet (moves P) :=
    (mw.preimage measurable_snd).inter
      (mp.preimage (measurable_fst.prodMk (act.comp measurable_swap)))
  have test (P : Set (X × X)) (mp : MeasurableSet P) :
      MeasurableSet {x | hit x (Section P x)} := by
    let := upgradeStandardBorel X
    have h := measurableSet_largeParameters (mm P mp) (isOpen_univ : IsOpen (univ : Set G))
    simp only [largeParameters, inter_univ] at h
    exact h
  let valid := {x | hit x B}
  have mv : MeasurableSet valid :=
    test (Prod.snd ⁻¹' B) (mb.preimage measurable_snd)
  let Stage := {P : Set (X × X) // MeasurableSet P ∧
    (∀ x, Section P x ⊆ B) ∧ (∀ x ∈ valid, hit x (Section P x)) ∧
    ∀ x y, agree x y → Section P x = Section P y}
  let start : Stage :=
    ⟨Prod.snd ⁻¹' B, mb.preimage measurable_snd, fun _ => Subset.rfl,
      fun _ h => h, fun _ _ _ => rfl⟩
  have step (n : ℕ) (P : Stage) : ∃ Q : Stage, Q.val ⊆ P.val ∧
      ∀ x u v, u ∈ Section Q.val x → v ∈ Section Q.val x → c n u = c n v := by
    let L (j : ℕ) := c n ⁻¹' {j}
    have ml (j : ℕ) : MeasurableSet (L j) := (mc n) (measurableSet_singleton j)
    let ok (x : X) (j : ℕ) := x ∉ valid ∨ hit x (Section P.val x ∩ L j)
    have ex (x : X) : ∃ j, ok x j := by
      by_cases hx : x ∈ valid
      · by_contra! hn
        have small (j : ℕ) : IsMeagre {g ∈ W | g • x ∈ Section P.val x ∩ L j} :=
          by_contra fun h => hn j (Or.inr h)
        apply P.property.2.2.1 x hx
        refine (isMeagre_iUnion small).mono ?_
        rintro g ⟨hg, hu⟩
        exact mem_iUnion.mpr ⟨c n (g • x), hg, hu, rfl⟩
      · exact ⟨0, Or.inl hx⟩
    let code (x : X) := Nat.find (ex x)
    have mcode : Measurable code := by
      apply measurable_find ex
      intro j
      exact mv.compl.union (test (P.val ∩ Prod.snd ⁻¹' L j)
        (P.property.1.inter ((ml j).preimage measurable_snd)))
    have same (x y : X) (e : agree x y) : code x = code y := by
      have iff (j : ℕ) : ok x j ↔ ok y j := by
        unfold ok
        rw [P.property.2.2.2 x y e]
        exact or_congr (not_congr (e B Subset.rfl mb))
          (e _ (inter_subset_left.trans (P.property.2.1 y))
            ((P.property.1.preimage measurable_prodMk_left).inter (ml j)))
      exact le_antisymm (Nat.find_min' (ex x) ((iff _).mpr (Nat.find_spec (ex y))))
        (Nat.find_min' (ex y) ((iff _).mp (Nat.find_spec (ex x))))
    let Q := {p : X × X | p ∈ P.val ∧ c n p.2 = code p.1}
    have mq : MeasurableSet Q := P.property.1.inter
      (measurableSet_eq_fun ((mc n).comp measurable_snd) (mcode.comp measurable_fst))
    have sec (x : X) : Section Q x = Section P.val x ∩ L (code x) := rfl
    have pos (x : X) (hx : x ∈ valid) : hit x (Section Q x) :=
      (Nat.find_spec (ex x)).resolve_left (not_not.mpr hx)
    have inv (x y : X) (e : agree x y) : Section Q x = Section Q y := by
      rw [sec, sec, P.property.2.2.2 x y e, same x y e]
    exact ⟨⟨Q, mq, fun x _ h => P.property.2.1 x h.1, pos, inv⟩,
      fun _ h => h.1, fun _ _ _ hu hv => hu.2.trans hv.2.symm⟩
  choose next sub color using step
  let stages : ℕ → Stage := Nat.rec start next
  have anti : Antitone (fun n => (stages n).val) :=
    antitone_nat_of_succ_le fun n => sub n (stages n)
  have pick (P : Stage) : ∃ z : X → X, Measurable z ∧ (∀ x, orbitRel G x (z x)) ∧
      ∀ x ∈ valid, z x ∈ Section P.val x ∧ move W x (z x) := by
    let T := moves P.val ∪ validᶜ ×ˢ (univ : Set G)
    have mt : MeasurableSet T := (mm _ P.property.1).union (mv.compl.prod MeasurableSet.univ)
    have good (x : X) : ¬ IsMeagre (Section T x) := by
      intro h
      by_cases hx : x ∈ valid
      · exact P.property.2.2.1 x hx (h.mono fun _ hg => Or.inl hg)
      · exact not_isMeagre_of_isOpen (isOpen_univ (X := G)) univ_nonempty
          (h.mono fun _ hg => Or.inr ⟨hx, hg⟩)
    obtain ⟨g, mg, hg⟩ := ordinary_c X G T mt good
    refine ⟨fun x => g x • x, act.comp (mg.prodMk measurable_id), fun x => ⟨g x, rfl⟩, ?_⟩
    intro x hx
    have h : (x, g x) ∈ moves P.val := (hg x).resolve_right (fun h => h.1 hx)
    exact ⟨h.2, g x, h.1, rfl⟩
  choose z mz oz hz using fun n => pick (stages (n+1))
  refine ⟨z, mz, oz, ?_⟩
  intro x hx y e n
  obtain ⟨hn, moveN⟩ := hz n x hx
  refine ⟨⟨(stages (n+1)).property.2.1 x hn, moveN⟩, fun m hnm => ?_⟩
  have hy : y ∈ valid := (e B Subset.rfl mb).mp hx
  have hm : z m y ∈ Section (stages (n+1)).val y :=
    anti (Nat.succ_le_succ hnm) (hz m y hy).1
  rw [← (stages (n+1)).property.2.2.2 x y e] at hm
  exact color n (stages n) x _ _ hn hm

end InvariantsUniversality.ProductsAndOrbit931

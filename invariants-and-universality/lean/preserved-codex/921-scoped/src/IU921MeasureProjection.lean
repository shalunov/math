import IU921MassTest

open Set Filter MeasureTheory Primrec
open scoped ENNReal
open InvariantsUniversality.RowPermutation (Ω μ)

namespace InvariantsUniversality.TypicalConstantSelection

theorem pr_two_pow : Primrec fun n : ℕ => (2 : ℕ)^n := by
  have h := nat_rec₁ (f := fun _ b => b*2) (1 : ℕ)
    ((nat_mul.comp snd (const 2)).to₂)
  apply h.of_eq
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,← ih]

variable {α : Type} [Primcodable α] {T : Test}

theorem cp_checked (ht : ComputablePred T)
    {y b : α → Word} {n : α → ℕ} {u : α → Bits × Word}
    (hy : Primrec y) (hb : Primrec b) (hn : Primrec n) (hu : Primrec u) :
    ComputablePred fun a => Checked T (y a) (b a) (n a) (u a) := by
  have s := fst.comp hu
  have v := snd.comp hu
  refine cp_and (Primrec.eq.comp (list_length.comp s) hn).computablePred ?_
  refine cp_and (Primrec.eq.comp (list_length.comp v) hn).computablePred ?_
  apply cp_and
  · apply cp_ball hn
    exact (nat_le.comp ((list_getD 0).comp (v.comp fst) snd)
      ((list_getD 0).comp (hb.comp fst) snd)).computablePred
  · apply cp_ball (nat_add.comp hn (const 1))
    exact cp_comp ht (((list_take.comp snd (s.comp fst)).pair
      (list_take.comp snd (hy.comp fst))).pair (list_take.comp snd (v.comp fst)))

theorem cp_mass (ht : ComputablePred T)
    {y b : α → Word} {n : α → ℕ} {L : α → Table}
    (hy : Primrec y) (hb : Primrec b) (hn : Primrec n) (hl : Primrec L) :
    ComputablePred fun a => Mass T (y a) (b a) (n a) (L a) := by
  apply cp_and (cp_nodup (list_map hl (fst.comp snd).to₂))
  apply cp_and (nat_le.comp (pr_two_pow.comp hn)
    (nat_mul.comp (list_length.comp hl) (const 2))).computablePred
  apply cp_mem hl
  exact cp_checked ht (hy.comp fst) (hb.comp fst) (hn.comp fst) snd

def bounds (s : Word) : Word := s.map fun i => (decodeD (α := ℕ × Table) i).1

def MassTree (T : Test) (z : Word × Word) : Prop :=
  ∀ n < z.2.length, Mass T (z.1.take n) ((bounds z.2).take n) n
    (dataAt (α := ℕ × Table) z.2 n).2

theorem computable_massTree (ht : ComputablePred T) : ComputablePred (MassTree T) := by
  have hb : Primrec bounds :=
    list_map Primrec.id ((fst.comp (pr_decodeD (α := ℕ × Table))).comp snd).to₂
  apply cp_ball (list_length.comp snd)
  exact cp_mass ht (list_take.comp snd (fst.comp fst))
    (list_take.comp snd (hb.comp (snd.comp fst))) snd
    (snd.comp ((pr_dataAt (α := ℕ × Table)).comp (snd.comp fst) snd))

theorem bounds_pref (w : Baire) (m : ℕ) :
    bounds (pref w m) = pref (fun i => (decodeD (α := ℕ × Table) (w i)).1) m := by
  simp [bounds,pref,Function.comp_def]

theorem mass_tree_spec (y : Baire) :
    (∃ w : Baire, ∀ n, MassTree T (pref y n,pref w n)) ↔
    ∃ b : Baire, ∀ n, 1/2 ≤ μ (feasible T y b n) := by
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨fun i => (decodeD (α := ℕ × Table) (w i)).1,fun n => ?_⟩
    have h := hw (n+1) n (by simp)
    dsimp only at h
    rw [bounds_pref,ptake _ (Nat.le_succ _),ptake _ (Nat.le_succ _)] at h
    exact mass_sound h
  · rintro ⟨b,hb⟩
    choose L hL using fun n => mass_complete (hb n)
    let w (i : ℕ) := Encodable.encode (b i,L i)
    refine ⟨w,fun m n hn => ?_⟩
    change n < (pref w m).length at hn
    rw [plen] at hn
    have e : bounds (pref w m) = pref b m := by simp only [bounds_pref,w,decodeD_encode]
    dsimp only
    rw [e,ptake _ hn.le,ptake _ hn.le,dataAt_pref w hn]
    simpa only [w,decodeD_encode] using hL n

/-- On a section with the zero-one alternative, testing at mass one half is exact. -/
theorem measure_projection {P : Set (Ω × Baire)} {S : Set Baire}
    (proj : Projection fieldRead P)
    (eq : ∀ᵐ x ∂μ, Prod.mk x ⁻¹' P = S) : Projection pref S := by
  obtain ⟨T,ht,he⟩ := proj
  refine ⟨MassTree T,computable_massTree ht, fun y => ?_⟩
  rw [mass_tree_spec]
  have e : ∀ᵐ x ∂μ, (∃ w, ∀ i, Pass T x y w i) ↔ y ∈ S := by
    filter_upwards [eq] with x hx
    exact (he (x,y)).symm.trans (Set.ext_iff.mp hx y)
  constructor
  · intro hy
    let R (x : Ω) (w : Baire) := ∀ i, Pass T x y w i
    have full : μ {x | ∃ w, R x w} = 1 := by
      rw [← measure_univ (μ := μ)]
      apply measure_congr
      filter_upwards [e] with x hx
      exact propext ⟨fun _ => mem_univ x, fun _ => hx.mpr hy⟩
    obtain ⟨b,hb⟩ := bound_witness R (1/2) (by
      rw [full]; exact ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top)
    refine ⟨b,fun n => (hb n).le.trans (measure_mono ?_)⟩
    rintro x ⟨w,hp,h⟩
    exact ⟨w,h,fun i _ => hp i⟩
  · rintro ⟨b,hb⟩
    obtain ⟨x,hx,hxy⟩ := ((frequent_of_levels T y b hb).and_eventually e).exists
    exact hxy.mp hx

theorem effective_measure {P : Set (Ω × Baire)} (h : OneSection (ae μ) P)
    (hp : LightfaceDelta11 P) : LightfaceSet (D (ae μ) P) := by
  obtain ⟨_,_,he⟩ := identify h
  refine ⟨measure_projection hp.1 he,measure_projection hp.2 ?_⟩
  filter_upwards [he] with x hx
  rw [preimage_compl,hx]

end InvariantsUniversality.TypicalConstantSelection

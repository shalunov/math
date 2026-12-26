import IU921Chains
import IU921FiniteChecks

open Set Filter Primrec
open InvariantsUniversality.RowPermutation (Ω)

namespace InvariantsUniversality.TypicalConstantSelection

abbrev Record := Node × ℕ
def request (k : ℕ) := decodeD (α := ℕ × Bits) k
def entry (w : Word) (k : ℕ) := dataAt (α := Record) w k

def DenseTree (T : Test) (z : Word × Word) : Prop :=
  ∀ k < z.2.length,
    let p := (entry z.2 k).1
    let j := (entry z.2 k).2
    let i := (request k).1
    p.2.length ≤ p.1.length ∧
    (∀ l < z.2.length, l ≤ p.2.length → T ((p.1.take l,z.1.take l),p.2.take l)) ∧
    (i < z.2.length → j < z.2.length →
      Extends (entry z.2 i).1 (request k).2 (entry z.2 j).1)

variable {T : Test} {α β : Type} [Primcodable α] [Primcodable β]

theorem cp_prefix {s t : α → List β} (hs : Primrec s) (ht : Primrec t) :
    ComputablePred fun a => s a <+: t a :=
  (Primrec.eq.comp hs (list_take.comp (list_length.comp hs) ht)).computablePred.of_eq
    fun _ => List.prefix_iff_eq_take.symm

theorem cp_extends {p q : α → Node} {s : α → Bits}
    (hp : Primrec p) (hs : Primrec s) (hq : Primrec q) :
    ComputablePred fun a => Extends (p a) (s a) (q a) := by
  apply cp_and (cp_prefix (list_append.comp (fst.comp hp) hs) (fst.comp hq))
  exact cp_and (cp_prefix (snd.comp hp) (snd.comp hq))
    (Primrec.eq.comp (list_length.comp (snd.comp hq))
      (nat_add.comp (list_length.comp (snd.comp hp)) (const 1))).computablePred

theorem computable_denseTree (ht : ComputablePred T) : ComputablePred (DenseTree T) := by
  have hr : Primrec request := pr_decodeD
  have he : Primrec₂ entry := pr_dataAt
  apply cp_ball (list_length.comp snd)
  have w : Primrec (fun p : (Word × Word) × ℕ => p.1.2) := snd.comp fst
  have k : Primrec (fun p : (Word × Word) × ℕ => p.2) := snd
  have l := list_length.comp w
  have s := fst.comp (fst.comp (he.comp w k))
  have v := snd.comp (fst.comp (he.comp w k))
  have i := fst.comp (hr.comp k)
  have j := snd.comp (he.comp w k)
  apply cp_and (nat_le.comp (list_length.comp v) (list_length.comp s)).computablePred
  apply cp_and
  · apply cp_ball l
    apply cp_imp (nat_le.comp snd (list_length.comp (v.comp fst))).computablePred
    exact cp_comp ht (((list_take.comp snd (s.comp fst)).pair
      (list_take.comp snd (fst.comp (fst.comp fst)))).pair (list_take.comp snd (v.comp fst)))
  · apply cp_imp (nat_lt.comp i l).computablePred
    apply cp_imp (nat_lt.comp j l).computablePred
    exact cp_extends (fst.comp (he.comp w i)) (snd.comp (hr.comp k)) (fst.comp (he.comp w j))

theorem dense_tree_spec (y : Baire) :
    (∃ w : Baire, ∀ n, DenseTree T (pref y n,pref w n)) ↔ ∃ g, DenseCode T y g := by
  constructor
  · rintro ⟨w,hw⟩
    let g (i : ℕ) := (decodeD (α := Record) (w i)).1
    have test (k n : ℕ) (hk : k < n) := hw n k (by simp [hk])
    refine ⟨g,fun i => ⟨⟨?_,?_⟩,?_⟩⟩
    · have h := (test i (i+1) (by omega)).1
      simpa only [entry,dataAt_pref w (Nat.lt_succ_self i)] using h
    · intro l hl
      let n := i+l+1
      have hi : i < n := by unfold n; omega
      have h := (test i n hi).2.1 l (by simp [n])
      simp only [entry,dataAt_pref w hi,ptake y (show l ≤ n by unfold n; omega)] at h
      exact h hl
    · intro a
      let k := Encodable.encode (i,a)
      let j := (decodeD (α := Record) (w k)).2
      let n := i+j+k+1
      have hk : k < n := by unfold n; omega
      have hi : i < n := by unfold n; omega
      have hj : j < n := by unfold n; omega
      have h := (test k n hk).2.2
      have er : request k = (i,a) := decodeD_encode _
      simp only [er,entry,dataAt_pref w hk,plen] at h
      have hh := h hi hj
      change Extends (dataAt (α := Record) (pref w n) i).1 a
        (dataAt (α := Record) (pref w n) j).1 at hh
      rw [dataAt_pref w hi,dataAt_pref w hj] at hh
      exact ⟨j,hh⟩
  · rintro ⟨g,hg⟩
    choose f hf using fun k => (hg (request k).1).2 (request k).2
    let w (k : ℕ) := Encodable.encode (g k,f k)
    refine ⟨w,fun n k hk => ?_⟩
    have e (i : ℕ) (hi : i < n) : entry (pref w n) i = (g i,f i) := by
      rw [entry,dataAt_pref w hi]
      exact decodeD_encode _
    simp only [plen] at hk
    simp only [e k hk,plen]
    refine ⟨(hg k).1.1,fun i hi hl => ?_,fun hi hj => ?_⟩
    · rw [ptake _ hi.le]
      exact (hg k).1.2 i hl
    · rw [e _ hi,e _ hj]
      exact hf k

theorem category_projection {P : Set (Ω × Baire)} {S : Set Baire}
    (proj : Projection fieldRead P)
    (eq : ∀ᶠ x in residual Ω, Prod.mk x ⁻¹' P = S) : Projection pref S := by
  obtain ⟨T,ht,he⟩ := proj
  refine ⟨DenseTree T,computable_denseTree ht, fun y => ?_⟩
  rw [dense_tree_spec]
  have e : ∀ᶠ x in residual Ω, (∃ w, ∀ i, Pass T x y w i) ↔ y ∈ S := by
    filter_upwards [eq] with x hx
    exact (he (x,y)).symm.trans (Set.ext_iff.mp hx y)
  constructor
  · exact fun hy => code_of_typical _ _ (e.mono fun _ hx => hx.mpr hy)
  · rintro ⟨g,hg⟩
    obtain ⟨x,hx,hxy⟩ := ((frequent_of_code hg).and_eventually e).exists
    exact hxy.mp hx

theorem effective_category {P : Set (Ω × Baire)} (h : OneSection (residual Ω) P)
    (hp : LightfaceDelta11 P) : LightfaceSet (D (residual Ω) P) := by
  let := RowCore.res_ne
  obtain ⟨_,_,he⟩ := identify h
  refine ⟨category_projection hp.1 he,category_projection hp.2 ?_⟩
  filter_upwards [he] with x hx
  rw [preimage_compl,hx]

end InvariantsUniversality.TypicalConstantSelection

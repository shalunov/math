import ProductBorel1634
import ShortPartition1634

/-! Countably many right coordinates per left branch of a probe, even
when the antichain of possible branches has no useful ground size bound.
A partition name for each entry of an ω-list records its projected row. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Borel
open Cardinal Order Set IU1631 IU1632 EastonGround EastonBV EastonBV.Name IU1637Cohen
universe u
variable {P : Type u} [Preorder P] {κ : Cardinal.{u}}

/-- A predense antichain supplies a full partition of the regular-open algebra. -/
def branchPartition (A : Set P) (ha : A.Pairwise (fun p q => ¬ SparseNames.Compatible p q))
    (hit : ∀ p : P, ∃ q ∈ A, SparseNames.Compatible p q) : Index (PosetRO P) A where
  piece t := condition t.val
  total := by
    apply eq_top_of_all_roSet
    intro p
    refine (roSet_iSup _ _).mpr fun q _ => ?_
    obtain ⟨t,ht,r,hrq,hrt⟩ := hit q
    exact ⟨r,hrq,⟨t,ht⟩,(condition_le_iff r (condition t)).mp (condition_mono hrt)⟩
  apart := fun i j ne => condition_disjoint_of_incompatible
    (ha i.property j.property (fun h => ne (Subtype.ext h)))

abbrev Tick := Color (ℵ₀ : Cardinal.{u})

/-- A countable list of rows containing every row touched by a coordinate
in the given countable support. The supplied map need only be injective. -/
theorem rows_list [Nonempty (Color κ)] (e : (Color κ × Probe.{u}) ↪ Coord κ)
    (S : Set (Coord κ)) (hs : S.Countable) :
    ∃ f : Tick.{u} → Color κ, ∀ i j, e (i,j) ∈ S → ∃ n, f n = i := by
  classical
  have : Nonempty Probe.{u} := colorNonempty (le_succ _)
  obtain ⟨d⟩ := (Cardinal.le_def (↥S) Tick.{u}).mp
    ((le_aleph0_iff_set_countable.mpr hs).trans_eq (mk_ord_toType _).symm)
  let proj (x : Coord κ) := (Function.invFun e x).1
  let f := Function.extend d (fun t : S => proj t.val) (fun _ => Classical.arbitrary (Color κ))
  refine ⟨f,fun i j hij => ⟨d ⟨e (i,j),hij⟩,?_⟩⟩
  unfold f proj
  rw [d.injective.extend_apply,Function.leftInverse_invFun e.injective (i,j)]

/-- Each listed row is a partition in the left algebra. Below any condition
forcing omission of i from the list, refine the left coordinate alone to
choose a section whose support, including U, avoids the entire row i. -/
theorem probe_list [Nonempty P] (hP : SparseSpectrum.ClosedBelow (succ ℵ₀) P)
    (hk : succ ℵ₀ < κ) (e : (Color κ × Probe.{u}) ↪ Coord κ)
    (U : Set (Coord κ)) (hU : U.Countable) (x : RealName (ProductRO P κ)) :
    ∃ z : Tick.{u} → Index (PosetRO P) (Color κ),
      ∀ (b : P) (i : Color κ), (∀ n, condition b ≤ ((z n).piece i)ᶜ) →
        ∃ r ≤ b, ∃ y : RealName (RO κ), ∃ S : Set (Coord κ),
          (∀ n, Section r (x n) (y n)) ∧ (∀ n, Supported S (y n)) ∧ U ⊆ S ∧
          ∀ j, e (i,j) ∉ S := by
  have : Nonempty (Color κ) := colorNonempty ((le_succ ℵ₀).trans hk.le)
  let D (p : P) := ∃ y : RealName (RO κ), ∀ n, Section p (x n) (y n)
  have hd : SparseNames.DenseBelow D := local_section hP (add_ccc κ) x
  obtain ⟨A,hA,ha,hit⟩ := SparseNames.exists_deciding_antichain D hd
  choose y hy using (fun t : A => hA t t.property)
  choose S hS hs using fun t => support_family (y t)
  choose f hf using fun t => rows_list e (U ∪ S t) (hU.union (hS t))
  let w := branchPartition A ha hit
  let z (n : Tick.{u}) := w.mix (fun t => pureColor (PosetRO P) (f t n))
  refine ⟨z,fun b i h => ?_⟩
  obtain ⟨t,ht,r,hrb,hrt⟩ := hit b
  let a : A := ⟨t,ht⟩
  refine ⟨r,hrb,y a,U ∪ S a,fun n => (hy a n).of_le hrt,
    fun n => (hs a n).mono subset_union_right,subset_union_left,?_⟩
  intro j hj
  obtain ⟨n,hn⟩ := hf a i j hj
  have hi : condition r ≤ (z n).piece i := by
    refine le_iSup_of_le a (le_inf (condition_mono hrt) ?_)
    change condition r ≤ (pureColor (PosetRO P) (f a n)).piece i
    rw [hn,pureColor_at]
    exact le_top
  have hz := le_inf hi ((condition_mono hrb).trans (h n))
  rw [inf_compl_eq_bot] at hz
  exact roSet_bot r ((condition_le_iff _ _).mp hz)

/-- Simultaneously omit one row in every probe support by strengthening
a given left condition. The domain of the named list is ω₁ × ω. -/
theorem omit_row (hk : succ ℵ₀ < κ)
    (hh : (cardinalCollapseTruth κ : PosetRO P) = ⊥)
    (z : Probe.{u} → Tick.{u} → Index (PosetRO P) (Color κ)) (p : P) :
    ∃ b ≤ p, ∃ i : Color κ, ∀ j n, condition b ≤ ((z j n).piece i)ᶜ := by
  have hs : #(Probe.{u} × Tick.{u}) < κ := by
    simp only [Probe,Tick,Color,mk_prod,lift_id,mk_ord_toType]
    exact (mul_eq_left (le_succ _) (le_succ _) aleph0_pos.ne').trans_lt hk
  have h := noShortPartition hh hs (fun j => z j.1 j.2)
  have hc := congrArg (fun a : PosetRO P => aᶜ) h
  simp only [compl_iInf,compl_iSup,compl_bot] at hc
  obtain ⟨b,hb,i,hi⟩ := condition_choose (p := p) (le_top.trans hc.ge)
  exact ⟨b,hb,i,fun j n => hi.trans (iInf_le _ (j,n))⟩

end IU1634.Borel

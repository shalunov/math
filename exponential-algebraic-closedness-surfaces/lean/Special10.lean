module
public import Rows10
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial Cardinal
namespace EAC.ResultI.Count.HP.Path
variable {a : ℝ} {n k : ℕ} {ι : Type} {S : Set (Point n)}
  {x : ι → H a} {f : ℝ → ι → ℂ} {p : ℝ → Point n}

theorem rep_eval (h : ∀ i, Rep (x i) (fun t => f t i)) (Q : MvPolynomial ι ℂ) :
    Rep (aeval x Q) (fun t => eval (f t) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp only [aeval_C,eval_C]; exact constRep _ _
  | add _ _ hi hj => simp only [map_add]; exact hi.add hj
  | mul_X _ j hi => simp only [map_mul,aeval_X,eval_X]; exact hi.mul (h j)

variable [Tame]

theorem spec_rank (h : ∀ i, Rep (x i) (fun t => f t i)) {v : Point n → ι → ℂ}
    (hv : ∀ᶠ t in 𝓝[>] a, p t ∈ S ∧ f t = v (p t)) (hd : ¬AtLeast S v k) :
    (geom (H a)).cRk (range x) < k := by
  classical
  by_contra! hl
  obtain ⟨B,hB⟩ := (geom (H a)).exists_isBasis (range x)
    (by simp [geom,AlgebraicIndependent.matroid_e])
  rw [← hB.cardinalMk_eq_cRk,← mk_fin] at hl
  obtain ⟨u⟩ := (Cardinal.le_def _ _).mp hl
  have hI : AlgebraicIndependent ℂ ((↑) : B → H a) := hB.indep
  choose s hs using fun j => (show ∃ i, x i = (u j).val from hB.subset (u j).property)
  have inj : Function.Injective s := fun i j he =>
    u.injective (Subtype.ext ((hs i).symm.trans (by rw [he,hs])))
  apply hd
  refine ⟨⟨s,inj⟩,fun g hg hz y => ?_⟩
  obtain ⟨Q,hQ⟩ := as_polynomial hg
  simp_rw [hQ] at hz ⊢
  have hc : aeval (fun j => x (s j)) Q = 0 := by
    apply ((rep_eval (f := fun t j => f t (s j)) (x := fun j => x (s j)) (fun j => h _) Q).eq
      (show Rep (0 : H a) (fun _ => 0) from rfl)).mpr
    filter_upwards [hv] with t ht
    simp only [ht.2]
    exact hz _ ht.1
  simp_rw [hs] at hc
  have e := (algebraicIndependent_iff_injective_aeval.mp
    (hI.comp u u.injective)) (hc.trans (map_zero _).symm)
  rw [e,map_zero]

omit [Tame] in
theorem Rep.row (b : Row n) {z : Fin n → H a} {g : ℝ → Vec n}
    (h : ∀ i, Rep (z i) (fun t => g t i)) :
    Rep (linear b z) (fun t => lin b (g t)) := by
  apply Rep.sum (x := fun i => (b i : H a)*z i) (f := fun i t => (b i : ℂ)*g t i)
  intro j
  exact (show Rep (b j : H a) (fun _ => (b j:ℂ)) by
    simpa only [map_intCast] using constRep a (b j)).mul (h j)

variable {K : Type} [Field K] [Algebra ℂ K] {q : (Point n → ℂ) →ₐ[ℂ] K}
  {F : fiberRing q} {E : Set (Point n)} {D : Display (q := q) F} {P : Pattern (ExpIndex n)}
namespace Lift
variable (L : Lift D P E a)
theorem xrank (hs : E ⊆ S) (hc : AddDim S 1) :
    (geom (H a)).cRk (range L.X) ≤ 1 := by
  have ht := spec_rank (f := fun t => (L.p t).1) (x := L.X) (p := L.p) L.rx
    (mem_of_superset (mem_nhdsWithin_of_mem_nhds L.near) (fun t h => ⟨hs (L.star t h).1,rfl⟩)) hc.2
  rw [Nat.cast_add,Nat.cast_one] at ht
  by_contra! h
  have he : ((1:ℕ) : Cardinal) < (geom (H a)).cRk (range L.X) := by simpa using h
  exact ht.not_ge (by simpa using natCast_add_one_le_iff.mpr he)

theorem xyrank (hd : ¬AtLeast E coords n) :
    (geom (H a)).cRk (range L.X ∪ range L.Y) < n := by
  have he : range L.X ∪ range L.Y = range (Sum.elim L.X L.Y) := by
    ext z
    constructor
    · rintro (⟨i,rfl⟩|⟨j,rfl⟩)
      · exact ⟨.inl i,rfl⟩
      exact ⟨.inr j,rfl⟩
    rintro ⟨(i|j),rfl⟩
    · exact .inl ⟨i,rfl⟩
    exact .inr ⟨j,rfl⟩
  rw [he]
  apply spec_rank (p := L.p) (f := fun t => coords (L.p t)) _ _ hd
  · rintro (i|i)
    · exact L.rx i
    exact L.ry i
  exact mem_of_superset (mem_nhdsWithin_of_mem_nhds L.near) (fun t h => ⟨(L.star t h).1,rfl⟩)

theorem freeze (hs : E ⊆ S) (hq : Generic S q) (hc : AddDim S 1) (hf : Free S)
    {b : Row n} (hb : b ≠ 0) (hz : ordinary a (linear b L.X) = 0) :
    ∀ j, ordinary a (L.X j) = 0 := by
  obtain ⟨c,he⟩ := (constants_exact _).mp hz
  have ht := ((Rep.row b (g := fun t => (L.p t).1) L.rx).eq (constRep a c)).mp he
  obtain ⟨u,hu,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ht.and
    (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds L.near)))
  let Z := (fun t => (L.p t).1) '' Ioo a u
  have fin : Z.Finite := by
    obtain ⟨C,hC⟩ := finite_lifts hq hc hf hb
    by_contra hin
    obtain ⟨s,hz,he⟩ := Set.Infinite.exists_subset_card_eq hin (C+1)
    have hle := hC c s (by
      intro x hx
      obtain ⟨t,h,rfl⟩ := hz hx
      exact ⟨⟨_,hs (L.star _ (hsub h).2).1,rfl⟩,(hsub h).1⟩)
    omega
  have conn : IsPreconnected Z :=
    isPreconnected_Ioo.image _ (L.cont.fst.mono fun _ ht => (hsub ht).2)
  have sub := conn.isDiscrete_iff_subsingleton.mp fin.isDiscrete
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr (show a < u from hu)
  intro j
  apply (constants_exact _).mpr
  refine ⟨(L.p t).1 j,((L.rx j).eq (constRep _ _)).mpr ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hu] with y hy
  exact congrFun (sub (show (L.p y).1 ∈ Z from ⟨y,hy,rfl⟩) ⟨t,ht,rfl⟩) j
end Lift
end EAC.ResultI.Count.HP.Path
end

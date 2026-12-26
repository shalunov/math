import IU1083Cylinders

/-! Counting marked words inside M. A finite graph into a von Neumann
natural witnesses an upper bound, with no internal cardinal oracle. -/
noncomputable section
namespace IU1083.FO.Counts
open IU1082 IUActualGroundForcing ZFSet Represented Numbers Text IU1083.Bracket
open scoped Classical
variable {M U : Z} {n : ℕ}

theorem finite_range {α : Type} [Fintype α] (b : Basic M) (f : α → Z)
    (h : ∀ i, f i ∈ M) : ZFSet.range f ∈ M := by
  have t (s : Finset α) : ZFSet.range (fun i : ↥s => f i.val) ∈ M := by
    induction s using Finset.induction_on with
    | empty =>
      convert b.empty using 1
      ext z
      simp
    | @insert a s _ ih =>
      convert Numbers.append b (h a) ih using 1
      ext z
      simp [mem_insert_iff,eq_comm]
  convert t Finset.univ using 1
  ext z
  simp

def Listed (M U w : Z) := ∃ t ∈ U, Prefix M t w
def Tagged (M U i w : Z) := Length w i ∧ Listed M U w

theorem listed_def (U w : Fin n) : Represented (fun M e => Listed M (e U) (e w)) := by
  unfold Listed
  apply existsIn
  apply prefix_def

theorem listed_iff (b : Basic M) (w : Word) :
    Listed M U (tag w) ↔ ∃ t : Word, tag t ∈ U ∧ t <+: w := by
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨_,_,⟨t,rfl,_⟩,_⟩ := h.2
    exact ⟨t,hx,(prefix_iff b _ _).mp h⟩
  · exact fun ⟨t,ht,p⟩ => ⟨_,ht,(prefix_iff b t w).mpr p⟩

theorem tagged_def (U i w : Fin n) : Represented (fun M e => Tagged M (e U) (e i) (e w)) :=
  (length_def w i).both (listed_def U w)

abbrev Name {i : ℕ} (x : ↥(marked U i)) := tag (List.ofFn x.val)

theorem tagged_iff (b : Basic M) (i : ℕ) (w : Z) :
    Tagged M U (nat i) w ↔ ∃ x : ↥(marked U i), Name x = w := by
  constructor
  · rintro ⟨⟨t,rfl,e⟩,h⟩
    obtain rfl := nat_injective e
    let f := fun j : Fin t.length => t[j.val]
    have eq : List.ofFn f = t := by simp [f]
    have k : f ∈ marked U t.length := by
      rw [marked,Finset.mem_filter,eq]
      exact ⟨Finset.mem_univ _,(listed_iff b t).mp h⟩
    exact ⟨⟨f,k⟩,congrArg tag eq⟩
  · rintro ⟨⟨f,hf⟩,rfl⟩
    exact ⟨(length_tag _ _).mpr (by simp),(listed_iff b _).mpr (Finset.mem_filter.mp hf).2⟩

def Bound (M U i m : Z) := ∃ F ∈ M,
  (∀ w ∈ M, Tagged M U i w → ∃ j ∈ m, pair w j ∈ F) ∧
  ∀ j ∈ m, ∀ w ∈ M, ∀ v ∈ M, pair w j ∈ F → pair v j ∈ F → w = v

theorem bound_def (U i m : Fin n) :
    Represented (fun M e => Bound M (e U) (e i) (e m)) := by
  unfold Bound
  apply Represented.some
  apply both
  · apply every
    apply arr
    · apply tagged_def
    apply existsIn
    apply pairMem
  apply allIn
  apply every
  apply every
  apply arr
  · apply pairMem
  apply arr
  · apply pairMem
  · apply equal

theorem bound_iff (b : Basic M) (i m : ℕ) :
    Bound M U (nat i) (nat m) ↔ (marked U i).card ≤ m := by
  suffices h : Bound M U (nat i) (nat m) ↔ Nonempty (↥(marked U i) ↪ Fin m) by
    simpa [Function.Embedding.nonempty_iff_card_le] using h
  constructor
  · rintro ⟨F,_,h,k⟩
    have one (x : ↥(marked U i)) : ∃ j : Fin m, pair (Name x) (nat j.val) ∈ F := by
      obtain ⟨z,hz,e⟩ := h _ (tag_in b _) ((tagged_iff b i _).mpr ⟨x,rfl⟩)
      obtain ⟨j,hj,rfl⟩ := in_nat hz
      exact ⟨⟨j,hj⟩,e⟩
    choose f hf using one
    refine ⟨⟨f,fun x y e => ?_⟩⟩
    have r := k _ (nat_lt.mpr (f y).isLt) _ (tag_in b _) _ (tag_in b _)
      (by rw [← e]; exact hf x) (hf y)
    exact Subtype.ext (List.ofFn_injective (tag_inj r))
  · rintro ⟨f⟩
    have h := finite_range b (fun x : ↥(marked U i) => pair (Name x) (nat (f x).val))
      (fun _ => b.pair (tag_in b _) (natural b _))
    refine ⟨_,h,?_,?_⟩
    · intro w _ hw
      obtain ⟨x,rfl⟩ := (tagged_iff b i w).mp hw
      exact ⟨_,nat_lt.mpr (f x).isLt,mem_range.mpr ⟨x,rfl⟩⟩
    · intro j _ w _ v _ p q
      obtain ⟨x,hx⟩ := mem_range.mp p
      obtain ⟨y,hy⟩ := mem_range.mp q
      obtain ⟨rfl,ex⟩ := pair_inj.mp hx
      obtain ⟨rfl,ey⟩ := pair_inj.mp hy
      exact congrArg Name (f.injective (Fin.ext (nat_injective (ex.trans ey.symm))))

end IU1083.FO.Counts

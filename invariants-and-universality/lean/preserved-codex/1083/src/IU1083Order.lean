import IU1083WordSyntax

/-! Ground initial words, their order, the sets of compatible prefixes
and extraction of the generic digits. -/
noncomputable section
namespace IU1083.FO.Text
open IU1082 IUActualGroundForcing ZFSet Represented Numbers
variable {n : ℕ} {M : Z}

theorem in_nat {x : Z} {i : ℕ} (h : x ∈ nat i) : ∃ j < i, nat j = x := by
  induction i with
  | zero => simp [nat] at h
  | succ i ih =>
    rw [Sentences.succ_eq,mem_insert_iff] at h
    rcases h with rfl|h
    · exact ⟨i,by omega,rfl⟩
    obtain ⟨j,hj,rfl⟩ := ih h
    exact ⟨j,by omega,rfl⟩

theorem digit_iff (s : Word) {i : ℕ} (h : i < s.length) :
    Digit (tag s) (nat i) ↔ s[i] = true := by
  rw [digit_tag]
  exact ⟨fun ⟨_,k⟩ => k,fun k => ⟨h,k⟩⟩

def Short (M x y : Z) := ∃ i ∈ M, ∃ j ∈ M, Length x i ∧ Length y j ∧ (i ∈ j ∨ i = j)
def Prefix (M x y : Z) := Short M x y ∧
    ∃ i ∈ M, Length x i ∧ ∀ j ∈ i, Digit x j ↔ Digit y j

theorem short_iff (b : Basic M) (s t : Word) :
    Short M (tag s) (tag t) ↔ s.length ≤ t.length := by
  simp only [Short,length_tag]
  constructor
  · rintro ⟨_,_,_,_,rfl,rfl,h|h⟩
    · exact (nat_lt.mp h).le
    · exact (nat_injective h).le
  · intro h
    exact ⟨_,natural b _,_,natural b _,rfl,rfl,h.lt_or_eq.imp nat_lt.mpr (congrArg nat)⟩

theorem short_def (x y : Fin n) : Represented (fun M e => Short M (e x) (e y)) := by
  unfold Short
  apply Represented.some
  apply Represented.some
  apply both
  · apply length_def
  apply both
  · apply length_def
  apply either
  · apply member
  · apply equal

theorem prefix_def (x y : Fin n) : Represented (fun M e => Prefix M (e x) (e y)) := by
  unfold Prefix
  apply both
  · apply short_def
  apply Represented.some
  apply both
  · apply length_def
  apply allIn
  apply equiv <;> apply digit_def

theorem prefix_iff (b : Basic M) (s t : Word) :
    Prefix M (tag s) (tag t) ↔ s <+: t := by
  simp only [Prefix,short_iff b,length_tag,List.prefix_iff_getElem]
  constructor
  · rintro ⟨h,_,_,rfl,k⟩
    exact ⟨h,fun i hi => Bool.eq_iff_iff.mpr ((digit_iff s hi).symm.trans
      ((k _ (nat_lt.mpr hi)).trans (digit_iff t (hi.trans_le h))))⟩
  · rintro ⟨h,k⟩
    refine ⟨h,_,natural b _,rfl,fun j hj => ?_⟩
    obtain ⟨i,hi,rfl⟩ := in_nat hj
    rw [digit_iff s hi,digit_iff t (hi.trans_le h),k i hi]

theorem order_mem : ∀ᶠ M in finiteZFC, order ∈ M := by
  filter_upwards [basic,words_mem,(prefix_def (n := 2) 1 0).pairs] with M b hw k
  convert k _ nilIn _ hw _ hw using 1
  apply ZFSet.ext
  intro z
  rw [order,mem_pairSep,mem_pairSep]
  constructor
  · rintro ⟨_,hx,_,hy,rfl,s,t,rfl,rfl,h⟩
    exact ⟨_,hx,_,hy,rfl,(prefix_iff b t s).mpr h⟩
  · rintro ⟨x,hx,y,hy,rfl,h⟩
    obtain ⟨s,rfl⟩ := mem_range.mp hx
    obtain ⟨t,rfl⟩ := mem_range.mp hy
    exact ⟨_,hx,_,hy,rfl,s,t,rfl,rfl,(prefix_iff b _ _).mp h⟩

theorem base : ∀ᶠ (M : Z) in finiteZFC, Countable (↥M) → Base M := by
  filter_upwards [basic,models,words_mem,order_mem] with M b h w o c
  exact ⟨b.trans,h,c,w,o⟩

theorem pre : ∀ᶠ M in finiteZFC, ∀ r ∈ M, prefixSet r ∈ M := by
  have h : Represented (fun M (e : Env 2) => ∃ i ∈ M, Length (e 0) i ∧
      ∀ j ∈ i, j ∈ e 1 ↔ Digit (e 0) j) := by
    apply Represented.some
    apply both
    · apply length_def
    apply allIn
    apply equiv
    · apply member
    · apply digit_def
  filter_upwards [basic,words_mem,h.sep] with M b hw k r hr
  convert k _ (nilIn.push hr) _ hw using 1
  apply ZFSet.ext
  intro z
  rw [prefixSet,mem_sep,mem_sep]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨w,rfl,f⟩
    refine ⟨_,natural b w.length,(length_tag w _).mpr rfl,fun j hj => ?_⟩
    obtain ⟨i,hi,rfl⟩ := in_nat hj
    exact (f i hi).trans (digit_iff w hi).symm
  · rintro ⟨_,_,⟨w,e,rfl⟩,f⟩
    change z = tag w at e
    subst z
    exact ⟨w,rfl,fun i hi => (f _ (nat_lt.mpr hi)).trans (digit_iff w hi)⟩

theorem read_mem : ∀ᶠ M in finiteZFC, ∀ T ∈ M, digits T ∈ M := by
  have h : Represented (fun _ (e : Env 2) => ∃ w ∈ e 1, Digit w (e 0)) := by
    apply existsIn
    apply digit_def
  filter_upwards [basic,h.sep] with M b k T ht
  convert k _ (nilIn.push ht) _ b.infinity using 1
  apply ZFSet.ext
  intro z
  rw [digits,mem_sep,mem_sep]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨i,rfl,w,hw,e,v⟩
    exact ⟨_,hw,w,i,e,rfl,rfl,v⟩
  · rintro ⟨_,hw,w,i,e,rfl,u,v⟩
    exact ⟨i,u,w,hw,e,v⟩

end IU1083.FO.Text

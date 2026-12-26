import IU1083Order

/-! Splitting and weaving the two actual tapes. The same parity test
works on ground reals and on finite words. -/
noncomputable section
namespace IU1083.FO.Text
open IU1082 IUActualGroundForcing ZFSet Represented Numbers PiNat
open InvariantsUniversality.JPCube (Cantor)
variable {n : ℕ} {M : Z}

def atIndex (c : Bool) (i : ℕ) := if c then 2*i+1 else 2*i
def Parity (c : Bool) (x y : Z) := ∃ i, x = nat i ∧ y = nat (atIndex c i)

theorem parity_def (c : Bool) (x y : Fin n) :
    Represented (fun _ e => Parity c (e x) (e y)) := by
  cases c
  · refine (plus_def x x y).change fun _ _ e _ => ?_
    constructor
    · rintro ⟨i,j,h,k,z⟩
      obtain rfl := nat_injective (h.symm.trans k)
      exact ⟨i,h,by simpa [atIndex,two_mul] using z⟩
    · rintro ⟨i,h,k⟩
      exact ⟨i,i,h,h,by simpa [atIndex,two_mul] using k⟩
  · have h : Represented (fun M e => ∃ j ∈ M, Plus (e x) (e x) j ∧ e y = insert j j) := by
      apply Represented.some
      apply both
      · apply plus_def
      · apply succ_def
    refine h.change fun _ b e _ => ?_
    constructor
    · rintro ⟨_,_,⟨i,j,h,k,rfl⟩,z⟩
      obtain rfl := nat_injective (h.symm.trans k)
      exact ⟨i,h,by simpa [atIndex,two_mul,Sentences.succ_eq] using z⟩
    · rintro ⟨i,h,k⟩
      exact ⟨_,natural b _,⟨i,i,h,h,rfl⟩,by simpa [atIndex,two_mul,Sentences.succ_eq] using k⟩

theorem parity_cases (i : ℕ) : (∃ j, i = 2*j) ∨ ∃ j, i = 2*j+1 := by
  by_cases h : i % 2 = 0
  · exact .inl ⟨i/2,by omega⟩
  · exact .inr ⟨i/2,by omega⟩

theorem real_cut (x : Cantor) (p : Z → Prop) (h : ∀ i, p (nat i) ↔ x i = true) :
    real x = ZFSet.omega.sep p := by
  apply ZFSet.ext
  intro z
  rw [mem_sep]
  constructor
  · intro hz
    obtain ⟨⟨i,hi⟩,rfl⟩ := mem_range.mp hz
    exact ⟨nat_omega i,(h i).mpr hi⟩
  · rintro ⟨hz,k⟩
    rw [omega_eq_nat_range] at hz
    obtain ⟨i,rfl⟩ := mem_range.mp hz
    exact (mem_real _ i).mpr ((h i).mp k)

theorem split_mem (c : Bool) : ∀ᶠ M in finiteZFC, ∀ z : Cantor, real z ∈ M →
    real (fun i => z (atIndex c i)) ∈ M := by
  have h : Represented (fun _ (e : Env 2) => ∃ j ∈ e 1, Parity c (e 0) j) := by
    apply existsIn
    apply parity_def
  filter_upwards [basic,h.sep] with M b s z hz
  rw [real_cut _ (fun i => ∃ j ∈ real z, Parity c i j) (by
    intro i
    constructor
    · rintro ⟨_,k,j,e,rfl⟩
      rw [nat_injective e]
      exact (mem_real _ _).mp k
    · exact fun k => ⟨_,(mem_real _ _).mpr k,i,rfl,rfl⟩)]
  exact s _ (nilIn.push hz) _ b.infinity

def Merge (p q : Z → Prop) (M z : Z) :=
  (∃ i ∈ M, Parity false i z ∧ p i) ∨ (∃ i ∈ M, Parity true i z ∧ q i)

theorem merge_at (b : Basic M) (p q : Z → Prop) (x y : Cantor) (i : ℕ)
    (hp : ∀ j, j ≤ i → (p (nat j) ↔ x j = true))
    (hq : ∀ j, j ≤ i → (q (nat j) ↔ y j = true)) :
    Merge p q M (nat i) ↔ weave x y i = true := by
  constructor
  · rintro (⟨_,_,⟨j,rfl,h⟩,v⟩|⟨_,_,⟨j,rfl,h⟩,v⟩)
    · have e : i = 2*j := nat_injective h
      rw [e,even_at]
      exact (hp j (by omega)).mp v
    · have e : i = 2*j+1 := nat_injective h
      rw [e,odd_at]
      exact (hq j (by omega)).mp v
  · intro t
    rcases parity_cases i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [even_at] at t
      exact .inl ⟨_,natural b j,⟨j,rfl,rfl⟩,(hp _ (by omega)).mpr t⟩
    · rw [odd_at] at t
      exact .inr ⟨_,natural b j,⟨j,rfl,rfl⟩,(hq _ (by omega)).mpr t⟩

theorem combine_mem : ∀ᶠ M in finiteZFC, ∀ x y, real x ∈ M → real y ∈ M →
    real (weave x y) ∈ M := by
  have h : Represented (fun M (e : Env 3) => Merge (· ∈ e 1) (· ∈ e 2) M (e 0)) := by
    unfold Merge
    apply either <;> apply Represented.some <;> apply both
    · apply parity_def
    · apply member
    · apply parity_def
    · apply member
  filter_upwards [basic,h.sep] with M b s x y hx hy
  rw [real_cut _ (Merge (· ∈ real x) (· ∈ real y) M) (fun i =>
    merge_at b _ _ _ _ i (fun j _ => mem_real x j) (fun j _ => mem_real y j))]
  exact s _ ((nilIn.push hy).push hx) _ b.infinity

theorem calc_mem : ∀ᶠ M in finiteZFC, Calc M := by
  filter_upwards [basic,pre,read_mem,split_mem false,split_mem true,combine_mem,
    Compute.recursive] with M b p r s t c u
  exact ⟨b.trans,p,r,fun z h => ⟨s z h,t z h⟩,c,u⟩

def Match (M a b v : Z) := Short M v a ∧ Short M v b ∧
  ∃ n ∈ M, Length v n ∧ ∀ i ∈ n, Merge (Digit a) (Digit b) M i ↔ Digit v i

theorem match_def (a b v : Fin n) : Represented (fun M e => Match M (e a) (e b) (e v)) := by
  unfold Match Merge
  apply both
  · apply short_def
  apply both
  · apply short_def
  apply Represented.some
  apply both
  · apply length_def
  apply allIn
  apply equiv
  · apply either <;> apply Represented.some <;> apply both
    · apply parity_def
    · apply digit_def
    · apply parity_def
    · apply digit_def
  · apply digit_def

theorem match_iff (h : Basic M) (a b v : Word) : Match M (tag a) (tag b) (tag v) ↔
    v.length ≤ a.length ∧ v.length ≤ b.length ∧ weave (pad a) (pad b) ∈ wordCylinder v := by
  simp only [Match,short_iff h,length_tag,mem_wordCylinder_iff]
  refine and_congr_right fun ha => and_congr_right fun hb => ?_
  have pad_bit (w : Word) {j} (hj : j < w.length) : Digit (tag w) (nat j) ↔ pad w j = true := by
    have t : pad w ∈ wordCylinder w := prependWord_mem_wordCylinder _ _
    rw [mem_wordCylinder_iff.mp t j hj,digit_iff w hj]
  have k (i : ℕ) (hi : i < v.length) :=
    merge_at h (Digit (tag a)) (Digit (tag b)) (pad a) (pad b) i
      (fun j hj => pad_bit _ (by omega)) (fun j hj => pad_bit _ (by omega))
  constructor
  · rintro ⟨_,_,rfl,t⟩ i hi
    exact Bool.eq_iff_iff.mpr ((k i hi).symm.trans
      ((t _ (nat_lt.mpr hi)).trans (digit_iff v hi)))
  · intro t
    refine ⟨_,natural h _,rfl,fun i hi => ?_⟩
    obtain ⟨j,hj,rfl⟩ := in_nat hi
    rw [k j hj,digit_iff v hj,t j hj]

theorem interleave : ∀ᶠ M in finiteZFC, ∀ D ∈ M, woven D ∈ M := by
  have h : Represented (fun M (e : Env 3) => ∃ v ∈ e 2, v ∈ words ∧ Match M (e 0) (e 1) v) := by
    apply existsIn
    apply both
    · apply word_def
    · apply match_def
  filter_upwards [basic,words_mem,h.pairs] with M b hw k D hd
  convert k _ (nilIn.push hd) _ hw _ hw using 1
  apply ZFSet.ext
  intro z
  rw [woven,mem_pairSep,mem_pairSep]
  constructor
  · rintro ⟨_,hx,_,hy,rfl,a,c,v,rfl,rfl,hv,m⟩
    exact ⟨_,hx,_,hy,rfl,_,hv,tag_mem _,(match_iff b _ _ _).mpr m⟩
  · rintro ⟨x,hx,y,hy,rfl,v,hv,hv',t⟩
    obtain ⟨a,rfl⟩ := mem_range.mp hx
    obtain ⟨c,rfl⟩ := mem_range.mp hy
    obtain ⟨w,rfl⟩ := mem_range.mp hv'
    exact ⟨_,hx,_,hy,rfl,a,c,w,rfl,rfl,hv,(match_iff b a c w).mp t⟩

end IU1083.FO.Text

import IU1083Numbers

/-! The retained words are Encodable.encode of List Bool, with the
exact Nat.pair cons constructor. The empty list has number zero. -/
noncomputable section
namespace IU1083.FO.Text
open IU1082 IUActualGroundForcing ZFSet Represented Numbers
variable {n : ℕ} {M x y : Z}

theorem tag_in (b : Basic M) (w : Word) : tag w ∈ M := natural b _

def Pop (c : Bool) (x y : Z) :=
  ∃ k, y = nat k ∧ x = nat (Nat.pair (Encodable.encode c) k + 1)
def Tail (x y : Z) := Pop false x y ∨ Pop true x y

theorem pop_tag (c : Bool) (s : Word) : Pop c x (tag s) ↔ x = tag (c :: s) := by
  constructor
  · rintro ⟨k,e,h⟩
    rw [← nat_injective e] at h
    exact h
  · exact fun h => ⟨_,rfl,h⟩

theorem code_def (c : Bool) (i : Fin n) :
    Represented (fun _ e => e i = nat (Encodable.encode c)) := by
  cases c
  · exact zero_def i
  have t : Represented (fun M e => ∃ z ∈ M, z = nat 0 ∧ e i = insert z z) := by
    apply Represented.some
    apply both
    · apply zero_def
    · apply succ_def
  refine t.change fun _ b e _ => ?_
  change _ ↔ e i = nat (0+1)
  rw [Sentences.succ_eq]
  exact ⟨fun ⟨_,_,rfl,h⟩ => h,fun h => ⟨_,natural b 0,rfl,h⟩⟩

theorem pop_def (c : Bool) (x y : Fin n) :
    Represented (fun _ e => Pop c (e x) (e y)) := by
  have h : Represented (fun M e => ∃ d ∈ M, d = nat (Encodable.encode c) ∧
      ∃ z ∈ M, Pairing d (e y) z ∧ e x = insert z z) := by
    apply Represented.some
    apply both
    · apply code_def
    apply Represented.some
    apply both
    · apply pairing_def
    · apply succ_def
  refine h.change fun M b e _ => ?_
  constructor
  · rintro ⟨_,_,rfl,_,_,⟨i,j,a,k,rfl⟩,u⟩
    exact ⟨j,k,by rw [nat_injective a,Sentences.succ_eq]; exact u⟩
  · rintro ⟨j,k,u⟩
    rw [Sentences.succ_eq] at u
    exact ⟨_,natural b _,rfl,_,natural b _,⟨_,j,rfl,k,rfl⟩,u⟩

theorem tail_def (x y : Fin n) : Represented (fun _ e => Tail (e x) (e y)) :=
  (pop_def false x y).either (pop_def true x y)

theorem steps_word (b : Basic M) (s : Word) :
    Steps M Tail n x (tag s) ↔ ∃ w : Word, w.length = n ∧ x = tag (w ++ s) := by
  constructor
  · intro h
    generalize e : tag s = y at h
    induction h generalizing s with
    | nil => exact ⟨[],rfl,e.symm⟩
    | @snoc n x y z _ _ k ih =>
      subst z
      have a : ∃ c : Bool, y = tag (c :: s) := by
        rcases k with k|k
        · exact ⟨false,(pop_tag _ _).mp k⟩
        · exact ⟨true,(pop_tag _ _).mp k⟩
      obtain ⟨c,hc⟩ := a
      obtain ⟨w,hw,eq⟩ := ih _ hc.symm
      exact ⟨w ++ [c],by simp [hw],by simpa using eq⟩
  · rintro ⟨w,rfl,rfl⟩
    induction w using List.reverseRecOn generalizing s with
    | nil => exact .nil (tag_in b s)
    | append_singleton w c ih =>
      simp only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append]
      apply Steps.snoc (ih (c :: s)) (tag_in b _)
      cases c
      · exact .inl ((pop_tag _ _).mpr rfl)
      · exact .inr ((pop_tag _ _).mpr rfl)

def Length (x i : Z) := ∃ w : Word, x = tag w ∧ i = nat w.length
def Digit (x i : Z) :=
  ∃ (w : Word) (j : ℕ) (h : j < w.length), x = tag w ∧ i = nat j ∧ w[j] = true

theorem length_tag (s : Word) (i : Z) : Length (tag s) i ↔ i = nat s.length := by
  constructor
  · rintro ⟨w,h,k⟩
    rwa [tag_inj h]
  · exact fun h => ⟨s,rfl,h⟩

theorem digit_tag (s : Word) (i : ℕ) :
    Digit (tag s) (nat i) ↔ ∃ h : i < s.length, s[i] = true := by
  constructor
  · rintro ⟨w,j,h,k,e,v⟩
    obtain rfl := tag_inj k
    obtain rfl := nat_injective e
    exact ⟨h,v⟩
  · exact fun ⟨h,v⟩ => ⟨s,i,h,rfl,rfl,v⟩

theorem length_def (x i : Fin n) : Represented (fun _ e => Length (e x) (e i)) := by
  have t : Represented (fun M e => Number (e i) ∧
      ∃ z ∈ M, z = nat 0 ∧ Run M (e i) (e x) z Tail) := by
    apply both (number_def i)
    apply Represented.some
    apply both
    · apply zero_def
    exact run_def i.succ x.succ 0 (fun _ _ => Tail) (fun _ => tail_def)
  refine t.change fun _ b e _ => ?_
  constructor
  · rintro ⟨⟨j,h⟩,_,_,rfl,k⟩
    rw [← h,run_iff b (natural b 0)] at k
    obtain ⟨w,hw,g⟩ := (steps_word b []).mp k
    exact ⟨w,by simpa using g,by rw [hw,h]⟩
  · rintro ⟨w,h,k⟩
    refine ⟨⟨_,k.symm⟩,_,natural b 0,rfl,?_⟩
    rw [k,run_iff b (natural b 0)]
    exact (steps_word b []).mpr ⟨w,rfl,by simpa using h⟩

theorem word_def (x : Fin n) : Represented (fun _ e => e x ∈ words) := by
  have t : Represented (fun M e => ∃ i ∈ M, Length (e x) i) := by
    apply Represented.some
    apply length_def
  refine t.change fun _ b _ _ => ?_
  rw [words,mem_range]
  exact ⟨fun ⟨_,_,w,h,_⟩ => ⟨w,h.symm⟩,
    fun ⟨w,h⟩ => ⟨_,natural b w.length,w,h.symm,rfl⟩⟩

theorem digit_def (x i : Fin n) : Represented (fun _ e => Digit (e x) (e i)) := by
  have t : Represented (fun M e => Number (e i) ∧ ∃ y ∈ M, ∃ z ∈ M,
      z ∈ words ∧ Pop true y z ∧ Run M (e i) (e x) y Tail) := by
    apply both (number_def i)
    apply Represented.some
    apply Represented.some
    apply both
    · apply word_def
    apply both
    · apply pop_def
    exact run_def i.succ.succ x.succ.succ 1 (fun _ _ => Tail) (fun _ => tail_def)
  refine t.change fun _ b e _ => ?_
  constructor
  · rintro ⟨⟨j,hj⟩,y,hy,z,_,hz,p,r⟩
    obtain ⟨s,rfl⟩ := mem_range.mp hz
    obtain rfl := (pop_tag _ _).mp p
    rw [← hj,run_iff b hy,steps_word b] at r
    obtain ⟨w,rfl,u⟩ := r
    refine ⟨_,_,by simp,u,hj.symm,?_⟩
    rw [List.getElem_append_right le_rfl]
    simp
  · rintro ⟨w,j,h,k,u,v⟩
    refine ⟨⟨j,u.symm⟩,_,tag_in b (true :: w.drop (j+1)),_,tag_in b (w.drop (j+1)),
      tag_mem _,(pop_tag _ _).mpr rfl,?_⟩
    rw [u,run_iff b (tag_in b _),steps_word b]
    refine ⟨w.take j,by simp [h.le],?_⟩
    rw [← v,← List.drop_eq_getElem_cons h,List.take_append_drop,k]

theorem words_mem : ∀ᶠ M in finiteZFC, words ∈ M := by
  filter_upwards [basic,(word_def (n := 1) 0).sep] with M b s
  convert s _ nilIn _ b.infinity using 1
  apply ZFSet.ext
  intro z
  rw [mem_sep]
  exact ⟨fun h => ⟨by obtain ⟨w,rfl⟩ := mem_range.mp h; exact nat_omega _,h⟩,And.right⟩

end IU1083.FO.Text

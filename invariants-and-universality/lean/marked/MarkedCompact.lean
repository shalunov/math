module
public import MarkedFinal
@[expose] public section
open Set Function Filter Topology TopologicalSpace
open scoped Topology
namespace InvariantsUniversality.MarkedCompact
open JPCube MarkedRoster

/-- Data slots are strictly separated, leaving at least one palette
slot between successive entries. -/
structure Schedule where
  slot : ℕ → ℕ
  zero : slot 0 = 0
  gap : ∀ i, slot i + 2 ≤ slot (i+1)

namespace Schedule

theorem mono (s : Schedule) : StrictMono s.slot :=
  strictMono_nat_of_lt_succ (fun i => (Nat.lt_add_of_pos_right (by decide : 0 < 2)).trans_le (s.gap i))

theorem self_le (s : Schedule) (i : ℕ) : i ≤ s.slot i := s.mono.id_le i

def anchor (s : Schedule) (n : ℕ) : ℕ :=
  Nat.find (p := fun i => n ≤ s.slot i) ⟨n,s.self_le n⟩

theorem anchor_spec (s : Schedule) (n : ℕ) : n ≤ s.slot (s.anchor n) :=
  Nat.find_spec (p := fun i => n ≤ s.slot i) ⟨n,s.self_le n⟩

theorem anchor_min (s : Schedule) {n i : ℕ} (h : n ≤ s.slot i) : s.anchor n ≤ i :=
  Nat.find_min' (p := fun k => n ≤ s.slot k) ⟨n,s.self_le n⟩ (m := i) h

theorem le_before_anchor (s : Schedule) {n i : ℕ} (hi : i < s.anchor n) :
    s.slot i < n := Nat.lt_of_not_ge (fun h => (Nat.not_le_of_lt hi) (s.anchor_min h))

theorem anchor_eq (s : Schedule) {n i : ℕ} (h1 : n ≤ s.slot i)
    (h2 : ∀ j < i, s.slot j < n) : s.anchor n = i :=
  le_antisymm (s.anchor_min h1) (le_of_not_gt fun h => (Nat.not_lt_of_le (s.anchor_spec n)) (h2 _ h))

@[simp] theorem anchor_slot (s : Schedule) (i : ℕ) : s.anchor (s.slot i) = i :=
  s.anchor_eq le_rfl fun _ hj => s.mono hj

theorem anchor_le (s : Schedule) (n : ℕ) : s.anchor n ≤ n := s.anchor_min (s.self_le n)

def gapCount (s : Schedule) (i : ℕ) : ℕ := s.slot i - i

theorem gapCount_mono (s : Schedule) : StrictMono s.gapCount := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := s.gap i
  have := s.self_le i
  simp only [gapCount]
  omega

def gapIndex (s : Schedule) (k : ℕ) : ℕ :=
  Nat.find (p := fun i => k < s.gapCount i) ⟨k+1,s.gapCount_mono.id_le (k+1)⟩

theorem gapIndex_spec (s : Schedule) (k : ℕ) : k < s.gapCount (s.gapIndex k) :=
  Nat.find_spec (p := fun i => k < s.gapCount i) ⟨k+1,s.gapCount_mono.id_le (k+1)⟩

theorem gapIndex_min (s : Schedule) {k i : ℕ} (hi : k < s.gapCount i) : s.gapIndex k ≤ i :=
  Nat.find_min' (p := fun j => k < s.gapCount j) ⟨k+1,s.gapCount_mono.id_le (k+1)⟩ (m := i) hi

theorem gapIndex_prev (s : Schedule) {k i : ℕ} (hi : i < s.gapIndex k) :
    s.gapCount i ≤ k :=
  le_of_not_gt fun hl => (Nat.not_le_of_lt hi) (s.gapIndex_min hl)

def address (s : Schedule) (n : ℕ) : ℕ ⊕ ℕ :=
  let i := s.anchor n
  if s.slot i = n then Sum.inl i else Sum.inr (n-i)

def position (s : Schedule) : ℕ ⊕ ℕ → ℕ
  | Sum.inl i => s.slot i
  | Sum.inr k => k+s.gapIndex k

@[simp] theorem address_data (s : Schedule) (i : ℕ) : s.address (s.slot i) = Sum.inl i := by
  simp [address]

theorem address_palette (s : Schedule) (k : ℕ) :
    s.address (k+s.gapIndex k) = Sum.inr k := by
  let i := s.gapIndex k
  have hlt : k < s.gapCount i := s.gapIndex_spec k
  have hi : k+i < s.slot i := by unfold gapCount at hlt; omega
  have he : s.anchor (k+i) = i := s.anchor_eq hi.le (fun j hj => by
    have h := s.gapIndex_prev hj
    unfold gapCount at h
    omega)
  change s.address (k+i) = Sum.inr k
  simp [address,he,hi.ne']

theorem address_rightInverse (s : Schedule) : LeftInverse s.address s.position := by
  intro v
  cases v with
  | inl i => exact s.address_data i
  | inr k => exact s.address_palette k

theorem position_rightInverse (s : Schedule) : LeftInverse s.position s.address := by
  intro n
  let i := s.anchor n
  have hi : i ≤ n := s.anchor_le n
  have hni : n ≤ s.slot i := s.anchor_spec n
  by_cases he : s.slot i = n
  · simp [address, show s.slot (s.anchor n) = n from he, position]
  · have hlt : n-i < s.gapCount i := by unfold gapCount; omega
    have hg : s.gapIndex (n-i) = i := le_antisymm (s.gapIndex_min hlt)
      (le_of_not_gt fun hf => by
        have hprev : i-1 < s.anchor n := by change i-1 < i; omega
        have hdprev := s.le_before_anchor hprev
        have hsubl : s.gapIndex (n-i) ≤ i-1 := by omega
        have h1 := s.gapCount_mono.monotone hsubl
        have h2 := s.gapIndex_spec (n-i)
        unfold gapCount at h1 h2
        omega)
    have ha : s.address n = Sum.inr (n-i) := by
      simp [address,i,show s.slot (s.anchor n) ≠ n from he]
    rw [ha]
    change n-i+s.gapIndex (n-i) = n
    omega

def addressEquiv (s : Schedule) : ℕ ≃ ℕ ⊕ ℕ where
  toFun := s.address
  invFun := s.position
  left_inv := s.position_rightInverse
  right_inv := s.address_rightInverse

theorem address_agree_tail {s t : Schedule} {N : ℕ}
    (h : ∀ i ≥ N, s.slot i = t.slot i) {n : ℕ} (hn : s.slot N ≤ n) :
    s.address n = t.address n := by
  let i := s.anchor n
  have hi : N ≤ i := le_of_not_gt fun hh => by
    have hlt := s.mono hh
    have hl := s.anchor_spec n
    exact (Nat.not_le_of_lt hlt) (hn.trans hl)
  have he : t.anchor n = i := t.anchor_eq ((h i hi) ▸ s.anchor_spec n)
    (fun j hj => by
      by_cases hjN : N ≤ j
      · simpa [← h j hjN] using s.le_before_anchor hj
      · exact (t.mono (Nat.lt_of_not_ge hjN)).trans_le ((h N le_rfl) ▸ hn))
  change (if s.slot i = n then _ else _) = (if t.slot (t.anchor n) = n then _ else _)
  rw [he,← h i hi]

end Schedule

def letter (s : Schedule) {A : Type*} (a : ℕ → A) (n : ℕ) : A ⊕ ℕ :=
  (s.address n).map a id

@[simp] theorem letter_data (s : Schedule) {A : Type*} (a : ℕ → A) (i : ℕ) :
    letter s a (s.slot i) = Sum.inl (a i) := by simp [letter]

theorem letter_is_data {s : Schedule} {A : Type*} {a : ℕ → A} {n : ℕ} {v : A}
    (h : letter s a n = Sum.inl v) : ∃ i, s.slot i = n ∧ a i = v := by
  cases he : s.address n with
  | inl i =>
    exact ⟨i,by simpa [he,Schedule.position] using s.position_rightInverse n,
      by simpa [letter,he] using h⟩
  | inr k => simp [letter,he] at h

theorem address_anchor_eq_of_data {s : Schedule} {n i : ℕ}
    (he : s.address n = Sum.inl i) : s.anchor n = i := by
  by_cases hb : s.slot (s.anchor n) = n
  · simpa [Schedule.address,hb] using he
  · simp [Schedule.address,hb] at he

theorem letter_injective {A : Type*} (s : Schedule) {a : ℕ → A} (ha : Injective a) :
    Injective (letter s a) := by
  intro i j h
  apply s.addressEquiv.injective
  change s.address i = s.address j
  cases hi : s.address i <;> cases hj : s.address j <;> simp_all [letter,ha.eq_iff]

theorem letter_range_data {A : Type*} (s : Schedule) (a : ℕ → A) (v : A) :
    Sum.inl v ∈ range (letter s a) ↔ v ∈ range a := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨i,_,hi⟩ := letter_is_data hn
    exact ⟨i,hi⟩
  · rintro ⟨i,rfl⟩
    exact ⟨s.slot i,letter_data s a i⟩

theorem letter_range_palette {A : Type*} (s : Schedule) (a : ℕ → A) (k : ℕ) :
    Sum.inr k ∈ range (letter s a) := by
  refine ⟨k+s.gapIndex k,?_⟩
  simp [letter,s.address_palette]

theorem letter_range_iff {A : Type*} (s t : Schedule) (a b : ℕ → A) :
    range (letter s a) = range (letter t b) ↔ range a = range b := by
  constructor
  · intro h
    ext v
    rw [← letter_range_data s, h, letter_range_data t]
  · intro h
    ext v
    cases v with
    | inl v => rw [letter_range_data,letter_range_data,h]
    | inr k => exact iff_of_true (letter_range_palette _ _ _) (letter_range_palette _ _ _)

theorem letter_forward {A : Type*} {s t : Schedule} {a b : ℕ → A} {N : ℕ}
    (hslot : ∀ i ≥ N, s.slot i = t.slot i) (hab : ∀ i ≥ N, a i = b i) :
    eventuallyEqual (letter s a) (letter t b) := by
  refine ⟨s.slot N,fun n hn => ?_⟩
  have he := Schedule.address_agree_tail hslot hn
  cases hsn : s.address n with
  | inl i =>
    have hd : s.slot i = n := by simpa [hsn,Schedule.position] using s.position_rightInverse n
    have hi : N ≤ i := (s.mono.le_iff_le).mp (hd.symm ▸ hn)
    rw [hsn] at he
    simp [letter,hsn,← he,hab _ hi]
  | inr k =>
    rw [hsn] at he
    simp [letter,hsn,← he]

theorem aligned_slots {A : Type*} {a b : ℕ → A} {s t : Schedule} {K : ℕ}
    (h : ∀ k ≥ K, letter s a k = letter t b k) :
    ∀ m, s.slot (s.anchor K + m) = t.slot (t.anchor K + m) := by
  have hdr :
      range (fun m => s.slot (s.anchor K + m)) ⊆ range (fun m => t.slot (t.anchor K + m)) := by
    rintro _ ⟨m,rfl⟩
    have hk : K ≤ s.slot (s.anchor K + m) :=
      (s.anchor_spec K).trans (s.mono.monotone (Nat.le_add_right _ _))
    have he : letter t b (s.slot (s.anchor K + m)) = Sum.inl (a (s.anchor K + m)) := by
      rw [← h _ hk,letter_data]
    obtain ⟨i,hi,_⟩ := letter_is_data he
    have ht : t.anchor K ≤ i := t.anchor_min (hi.symm ▸ hk)
    exact ⟨i-t.anchor K,congrArg t.slot (by omega : t.anchor K+(i-t.anchor K)=i) |>.trans hi⟩
  have hdr' :
      range (fun m => t.slot (t.anchor K + m)) ⊆ range (fun m => s.slot (s.anchor K + m)) := by
    rintro _ ⟨m,rfl⟩
    have hk : K ≤ t.slot (t.anchor K + m) :=
      (t.anchor_spec K).trans (t.mono.monotone (Nat.le_add_right _ _))
    have he : letter s a (t.slot (t.anchor K + m)) = Sum.inl (b (t.anchor K + m)) := by
      rw [h _ hk,letter_data]
    obtain ⟨i,hi,_⟩ := letter_is_data he
    have hs : s.anchor K ≤ i := s.anchor_min (hi.symm ▸ hk)
    exact ⟨i-s.anchor K,congrArg s.slot (by omega : s.anchor K+(i-s.anchor K)=i) |>.trans hi⟩
  exact congrFun (StrictMono.eq_of_range_eq (fun _ _ hm => s.mono (Nat.add_lt_add_left hm _))
    (fun _ _ hm => t.mono (Nat.add_lt_add_left hm _)) (Subset.antisymm hdr hdr'))

theorem aligned_tail_indices {A : Type*} {a b : ℕ → A} (ha : Injective a) (hb : Injective b)
    (hr : range a = range b) {i j : ℕ} (h : ∀ m, a (i+m) = b (j+m)) : i = j := by
  classical
  have he : (Finset.range i).image a = (Finset.range j).image b := by
    have turn {a b : ℕ → A} {i j : ℕ} (ha : Injective a) (hr : range a = range b)
        (h : ∀ m, a (i+m) = b (j+m)) :
        (Finset.range i).image a ⊆ (Finset.range j).image b := by
      intro v hv
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hv
      have hki := Finset.mem_range.mp hk
      obtain ⟨u,hu⟩ : a k ∈ range b := hr ▸ mem_range_self k
      refine Finset.mem_image.mpr ⟨u,Finset.mem_range.mpr ?_,hu⟩
      apply lt_of_not_ge
      intro hge
      have he : b (j+(u-j)) = b u := congrArg b (by omega)
      have hk' := h (u-j)
      rw [he,hu] at hk'
      have hk'' := ha hk'
      omega
    exact Finset.Subset.antisymm (turn ha hr h) (turn hb hr.symm (fun m => (h m).symm))
  have hc := congrArg Finset.card he
  simpa [Finset.card_image_of_injective,ha,hb] using hc

theorem letter_reverse {A : Type*} {a b : ℕ → A} (ha : Injective a) (hb : Injective b)
    {s t : Schedule} (hR : range (letter s a) = range (letter t b))
    (h : eventuallyEqual (letter s a) (letter t b)) : eventuallyEqual a b := by
  obtain ⟨N,hN⟩ := h
  have hdata (m : ℕ) : a (s.anchor N + m) = b (t.anchor N + m) := by
    have he := hN (s.slot (s.anchor N + m))
      ((s.anchor_spec N).trans (s.mono.monotone (Nat.le_add_right _ _)))
    rw [letter_data,aligned_slots hN m,letter_data] at he
    exact Sum.inl.inj he
  have he := aligned_tail_indices ha hb ((letter_range_iff _ _ _ _).mp hR) hdata
  refine ⟨s.anchor N,fun m hm => ?_⟩
  simpa [← he, Nat.add_sub_of_le hm] using hdata (m-s.anchor N)

def Separates (A : Finset Cantor) (n : ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ k < n, x k ≠ y k

theorem exists_separation (A : Finset Cantor) : ∃ n, Separates A n := by
  classical
  have hd (x y : Cantor) (h : x ≠ y) : ∃ j, x j ≠ y j := by
    by_contra he
    push Not at he
    exact h (funext he)
  let f (p : Cantor × Cantor) : ℕ :=
    if h : p.1 ≠ p.2 then (hd p.1 p.2 h).choose else 0
  refine ⟨(A.product A).sup f+1,fun x hx y hy hne => ⟨f (x,y),?_,?_⟩⟩
  · exact Nat.lt_succ_of_le (Finset.le_sup (b := (x,y)) (Finset.mem_product.mpr ⟨hx,hy⟩))
  · simp only [f,dite_eq_left hne]
    exact (hd x y hne).choose_spec

noncomputable def sep (A : Finset Cantor) : ℕ := by
  classical
  exact Nat.find (exists_separation A)

theorem sep_spec (A : Finset Cantor) : Separates A (sep A) := by
  classical
  exact Nat.find_spec (exists_separation A)

theorem sep_min {A : Finset Cantor} {n : ℕ} (h : Separates A n) : sep A ≤ n := by
  classical
  exact Nat.find_min' (exists_separation A) h

theorem sep_mono {A B : Finset Cantor} (h : A ⊆ B) : sep A ≤ sep B :=
  sep_min (fun x hx y hy he => sep_spec B x (h hx) y (h hy) he)

noncomputable def rosterSet (a : Row) (i : ℕ) : Finset Cantor := by
  classical
  exact (Finset.range (i+1)).image a.val

theorem rosterSet_iff (a : Row) (i : ℕ) (x : Cantor) :
    x ∈ rosterSet a i ↔ ∃ j ≤ i, a.val j = x := by
  classical
  simp [rosterSet,Finset.mem_image]

theorem sep_roster_iff (a : Row) (i N : ℕ) :
    Separates (rosterSet a i) N ↔
      ∀ j ≤ i, ∀ k ≤ i, j ≠ k → ∃ d < N, a.val j d ≠ a.val k d := by
  constructor
  · intro h j hj k hk hne
    apply h _ ((rosterSet_iff ..).mpr ⟨j,hj,rfl⟩) _ ((rosterSet_iff ..).mpr ⟨k,hk,rfl⟩)
    exact fun he => hne (a.property he)
  · intro h x hx y hy hn
    obtain ⟨j,hj,rfl⟩ := (rosterSet_iff ..).mp hx
    obtain ⟨k,hk,rfl⟩ := (rosterSet_iff ..).mp hy
    exact h j hj k hk fun he => hn (he ▸ rfl)

noncomputable def rowSchedule (a : Row) : Schedule where
  slot := fun i => sep (rosterSet a i) + 2*i
  zero := by
    have h0 : sep (rosterSet a 0) ≤ 0 := sep_min ((sep_roster_iff a 0 0).mpr (fun j hj k hk hne =>
      False.elim (hne (by omega))))
    omega
  gap := by
    intro i
    have hp : rosterSet a i ⊆ rosterSet a (i+1) := by
      intro x hx
      obtain ⟨j,hj,he⟩ := (rosterSet_iff ..).mp hx
      exact (rosterSet_iff ..).mpr ⟨j,by omega,he⟩
    have hm := sep_mono hp
    omega

theorem rosterSet_eq_tail {a b : Row} (hR : range a.val = range b.val) {N : ℕ}
    (he : ∀ j ≥ N, a.val j = b.val j) {i : ℕ} (hi : N ≤ i) :
    rosterSet a i = rosterSet b i := by
  have one {a b : Row} (hr : range a.val = range b.val)
      (he : ∀ j ≥ N, a.val j = b.val j) : rosterSet a i ⊆ rosterSet b i := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := (rosterSet_iff ..).mp hx
    obtain ⟨k,hk⟩ : a.val j ∈ range b.val := hr ▸ mem_range_self j
    refine (rosterSet_iff ..).mpr ⟨k,?_ ,hk⟩
    by_contra hn
    have hjk : a.val k = a.val j := (he k (by omega)).trans hk
    have hkj := a.property hjk
    omega
  exact Finset.Subset.antisymm (one hR he) (one hR.symm (fun j hj => (he j hj).symm))

theorem sep_local (a : Row) (i : ℕ) :
    ∀ᶠ b : Row in 𝓝 a, sep (rosterSet b i) = sep (rosterSet a i) := by
  classical
  let N := sep (rosterSet a i)
  let D : Set Row := {b | ∀ j ≤ i, b.val j ∈ PiNat.cylinder (a.val j) N}
  have ho : IsOpen D := by
    rw [show D = Subtype.val ⁻¹' (Iio (i+1)).pi (fun j => PiNat.cylinder (a.val j) N) by
      ext b
      simp [D,Set.mem_pi]]
    exact (isOpen_set_pi (finite_lt_nat _) (fun j _ => PiNat.isOpen_cylinder _ _ _)).preimage
      continuous_subtype_val
  have hDa : a ∈ D := fun _ _ => PiNat.mem_cylinder_iff.mpr fun _ _ => rfl
  filter_upwards [ho.mem_nhds hDa] with b hb
  have hh : ∀ n ≤ N, Separates (rosterSet a i) n ↔ Separates (rosterSet b i) n := by
    intro n hn
    rw [sep_roster_iff,sep_roster_iff]
    have hx (j) (hj : j ≤ i) (d) (hd : d < n) : b.val j d = a.val j d :=
      PiNat.mem_cylinder_iff.mp (hb j hj) d (hd.trans_le hn)
    constructor
    · intro h j hj k hk hne
      obtain ⟨d,hd,hne⟩ := h j hj k hk hne
      exact ⟨d,hd,by rwa [hx j hj d hd,hx k hk d hd]⟩
    · intro h j hj k hk hne
      obtain ⟨d,hd,hne⟩ := h j hj k hk hne
      exact ⟨d,hd,by rwa [← hx j hj d hd,← hx k hk d hd]⟩
  have hl : sep (rosterSet b i) ≤ N := sep_min ((hh N le_rfl).mp (sep_spec _))
  exact le_antisymm hl (sep_min ((hh _ hl).mpr (sep_spec _)))

theorem slot_local (a : Row) (i : ℕ) :
    ∀ᶠ b : Row in 𝓝 a, (rowSchedule b).slot i = (rowSchedule a).slot i := by
  filter_upwards [sep_local a i] with b hb
  simp [rowSchedule,hb]

theorem schedule_address_local (a : Row) (n : ℕ) :
    ∀ᶠ b : Row in 𝓝 a, (rowSchedule b).address n = (rowSchedule a).address n := by
  have h := (eventually_all_finset (Finset.range (n+1))).mpr (fun i _ => slot_local a i)
  filter_upwards [h] with b hb
  let i := (rowSchedule a).anchor n
  have hi := (rowSchedule a).anchor_le n
  have hb' (j : ℕ) (hj : j ≤ n) :
      (rowSchedule b).slot j = (rowSchedule a).slot j := hb j (Finset.mem_range.mpr (by omega))
  have he : (rowSchedule b).anchor n = i := (rowSchedule b).anchor_eq
    (by rw [hb' _ hi]; exact (rowSchedule a).anchor_spec n)
    (fun j hj => by rw [hb' _ (hj.le.trans hi)]; exact (rowSchedule a).le_before_anchor hj)
  simp [Schedule.address,he,hb' _ hi,i]

def codeLetter : Cantor ⊕ ℕ → Cantor
  | Sum.inl a => fun | 0 => true | n+1 => a n
  | Sum.inr i => fun | 0 => false | n+1 => decide (n = i)

theorem codeLetter_inj : Injective codeLetter := by
  intro x y h
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      congr
      exact funext (fun k => congrFun h (k+1))
    | inr j => have he := congrFun h 0; contradiction
  | inr i =>
    cases y with
    | inl b => have he := congrFun h 0; contradiction
    | inr j => simpa [codeLetter] using congrFun h (i+1)

theorem continuous_codeLeft : Continuous (fun x : Cantor => codeLetter (Sum.inl x)) := by
  apply continuous_pi
  rintro (_|n)
  · exact continuous_const
  · exact continuous_apply n

noncomputable def compactCode (a : Row) : Row :=
  ⟨codeLetter ∘ letter (rowSchedule a) a.val,
    codeLetter_inj.comp (letter_injective _ a.property)⟩

theorem compactCode_head (a : Row) : (compactCode a).val 0 = codeLetter (Sum.inl (a.val 0)) := by
  have he := letter_data (rowSchedule a) a.val 0
  rw [(rowSchedule a).zero] at he
  exact congrArg codeLetter he

theorem compactCode_relation (a b : Row) :
    R (compactCode a) (compactCode b) ↔ R a b := by
  change (range (codeLetter ∘ letter (rowSchedule a) a.val) =
    range (codeLetter ∘ letter (rowSchedule b) b.val) ∧
    eventuallyEqual (codeLetter ∘ letter (rowSchedule a) a.val)
      (codeLetter ∘ letter (rowSchedule b) b.val)) ↔
      (range a.val = range b.val ∧ eventuallyEqual a.val b.val)
  rw [range_comp,range_comp,codeLetter_inj.image_injective.eq_iff]
  have he : eventuallyEqual (codeLetter ∘ letter (rowSchedule a) a.val)
      (codeLetter ∘ letter (rowSchedule b) b.val) ↔
      eventuallyEqual (letter (rowSchedule a) a.val) (letter (rowSchedule b) b.val) := by
    unfold eventuallyEqual
    simp only [Function.comp_apply,codeLetter_inj.eq_iff]
  rw [he]
  constructor
  · rintro ⟨hR,ht⟩
    exact ⟨(letter_range_iff _ _ _ _).mp hR,letter_reverse a.property b.property hR ht⟩
  · rintro ⟨hr,N,h⟩
    refine ⟨(letter_range_iff _ _ _ _).mpr hr,letter_forward (N := N) (fun i hi => ?_) h⟩
    simp [rowSchedule,rosterSet_eq_tail hr h hi]

theorem continuous_compactCode : Continuous compactCode := by
  refine (continuous_pi fun n => continuous_iff_continuousAt.mpr fun a => ?_).subtype_mk _
  have he := schedule_address_local a n
  cases hh : (rowSchedule a).address n with
  | inl i =>
    have hc : Continuous (fun x : Row => codeLetter (Sum.inl (x.val i))) :=
      continuous_codeLeft.comp ((continuous_apply i).comp continuous_subtype_val)
    apply (continuous_iff_continuousAt.mp hc a).congr
    filter_upwards [he] with b hb
    simp [letter,hb,hh]
  | inr p =>
    have hconst : ContinuousAt (fun _ : Row => codeLetter (Sum.inr p)) a := continuousAt_const
    apply hconst.congr
    filter_upwards [he] with b hb
    simp [letter,hb,hh]

/-- An explicit closed compact set of injective rows: later slots
bound the length needed to distinguish each earlier slot. -/
def fixedRawCarrier : Set (ℕ → Cantor) :=
  {r | ∀ i j : ℕ, i < j → ∃ k < j+2, r i k ≠ r j k}

theorem fixedRawCarrier_closed : IsClosed fixedRawCarrier := by
  rw [show fixedRawCarrier =
    ⋂ (i : ℕ), ⋂ j ∈ {j : ℕ | i < j}, ⋃ k ∈ Iio (j+2),
      {r : ℕ → Cantor | r i k ≠ r j k} by ext r; simp [fixedRawCarrier]]
  refine isClosed_iInter fun i => isClosed_biInter fun j _ => (finite_lt_nat _).isClosed_biUnion fun k _ => ?_
  let b (r : ℕ → Cantor) := (r i k,r j k)
  have hb : Continuous b := (((continuous_apply k).comp (continuous_apply i)).prodMk
    ((continuous_apply k).comp (continuous_apply j)))
  exact (isClosed_discrete {p : Bool × Bool | p.1 ≠ p.2}).preimage hb

theorem fixedRawCarrier_injective {r : ℕ → Cantor} (hr : r ∈ fixedRawCarrier) : Injective r := by
  intro i j h
  rcases lt_trichotomy i j with hi | he | hj
  · obtain ⟨k,_,hk⟩ := hr _ _ hi
    exact False.elim (hk (congrFun h k))
  · exact he
  · obtain ⟨k,_,hk⟩ := hr _ _ hj
    exact False.elim (hk (congrFun h.symm k))

def fixedCarrier : Set Row := Subtype.val ⁻¹' fixedRawCarrier

theorem fixedCarrier_compact : IsCompact fixedCarrier := by
  apply (Topology.IsEmbedding.subtypeVal (p := fun a : ℕ → Cantor => Injective a)).isCompact_iff.mpr
  have h : Subtype.val '' fixedCarrier = fixedRawCarrier := by
    ext a
    refine ⟨fun ⟨r,hr,hra⟩ => hra ▸ hr,fun h => ⟨⟨a,fixedRawCarrier_injective h⟩,h,rfl⟩⟩
  rw [h]
  exact fixedRawCarrier_closed.isCompact

theorem compactCode_mem_fixed (a : Row) : compactCode a ∈ fixedCarrier := by
  intro i j hij
  let s := rowSchedule a
  change ∃ k < j+2, codeLetter (letter s a.val i) k ≠ codeLetter (letter s a.val j) k
  cases hI : s.address i with
  | inl u =>
    cases hJ : s.address j with
    | inl v =>
      have hui : s.slot u = i := by simpa [hI,Schedule.position] using s.position_rightInverse i
      have hvj : s.slot v = j := by simpa [hJ,Schedule.position] using s.position_rightInverse j
      have huv : u < v := s.mono.lt_iff_lt.mp (hui.symm ▸ hvj.symm ▸ hij)
      obtain ⟨k,hk,hne⟩ := (sep_roster_iff a v _).mp (sep_spec _) u huv.le v le_rfl huv.ne
      refine ⟨k+1,?_ ,?_⟩
      · change sep (rosterSet a v) + 2*v = j at hvj
        omega
      · simpa [letter,hI,hJ,codeLetter] using hne
    | inr v => exact ⟨0,by omega,by simp [letter,hI,hJ,codeLetter]⟩
  | inr u =>
    cases hJ : s.address j with
    | inl v => exact ⟨0,by omega,by simp [letter,hI,hJ,codeLetter]⟩
    | inr v =>
      have hne : u ≠ v := fun h => by
        have hi : s.address i = s.address j := hI.trans (h ▸ hJ.symm)
        exact hij.ne (s.addressEquiv.injective hi)
      have hui : u + s.gapIndex u = i := by simpa [hI,Schedule.position] using s.position_rightInverse i
      refine ⟨u+1,by omega,?_⟩
      simp [letter,hI,hJ,codeLetter,hne]

/-- A single uniform compact template for the two literal comparisons.
This is the fixed-carrier subproof of `mr:row`; cofinality and
the analytic family in arbitrary comeager tests are separate. -/
theorem fixed_compact_carrier :
    ∃ K : Set Row, IsCompact K ∧ K.Nonempty ∧
      ∃ f : Row → Row, Continuous f ∧ Measurable f ∧ range f ⊆ K ∧
        (∀ a b, R (f a) (f b) ↔ R a b) ∧
        ∀ a b, (f a).val 0 = (f b).val 0 ↔ a.val 0 = b.val 0 := by
  let a (i : ℕ) : Cantor := fun k => decide (i = k)
  have ha : Injective a := by
    intro i j h
    have he := congrFun h i
    simpa [a,eq_comm] using he
  refine ⟨fixedCarrier,fixedCarrier_compact,⟨compactCode ⟨a,ha⟩,compactCode_mem_fixed _⟩,
    compactCode,continuous_compactCode,continuous_compactCode.measurable,
    range_subset_iff.mpr compactCode_mem_fixed,compactCode_relation,fun a b => ?_⟩
  simp [compactCode_head,codeLetter_inj.eq_iff]

end InvariantsUniversality.MarkedCompact

import IUBranch

/-! The original bit enumeration is already parent-before-child.
Negative observations introduce no generators at any depth. -/
noncomputable section
namespace ToralAbC.Nested.History
open Symbolic Branch Encodable

theorem encode_node (i : ℕ) : encode (node i) = i := by
  obtain ⟨u,h,hu⟩ := Denumerable.denumerable_list_aux (α := ℕ) i
  change decode (α := List ℕ) i = some u at h
  rw [node,h]
  exact hu

theorem node_injective : Function.Injective node :=
  Function.LeftInverse.injective encode_node

theorem before (u v : List ℕ) (hv : v ≠ []) : encode u < encode (u++v) := by
  induction u with
  | nil =>
    cases v
    · contradiction
    · simp
  | cons a u ih =>
    rw [List.cons_append,encode_list_cons,encode_list_cons]
    exact Nat.succ_lt_succ (Nat.pair_lt_pair_right _ ih)

theorem prefix_before (u : List ℕ) (m : ℕ) (h : m < u.length) :
    encode (u.take m) < encode u := by
  have hh := before (u.take m) (u.drop m) (by simp [not_le,h])
  rwa [List.take_append_drop] at hh

theorem seen_iff (T : Trees) (N r : ℕ) (u : List ℕ) :
    u ∈ seen (cut (bits T) N) r ↔
      u.length = r+1 ∧ T.val u = true ∧ encode u < N := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨_,hp,hl⟩ := Finset.mem_filter.mp hi
    refine ⟨by rw [List.length_take,min_eq_left hl],prefix_mem hp _,?_⟩
    rcases hl.eq_or_lt with e|e
    · rw [e,List.take_length,encode_node];exact i.isLt
    · exact (prefix_before _ _ e).trans ((encode_node _).trans_lt i.isLt)
  · rintro ⟨hl,h,hN⟩
    let i : Fin N := ⟨_,hN⟩
    have hn : node i.val = u := by simp [i,node]
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,?_⟩
    · change T.val (node i.val) = true
      rw [hn,h]
    · rw [hn,hl]
    · rw [hn,← hl,List.take_length]

theorem negative (T : Trees) (n r : ℕ) (h : bits T n = false) :
    seen (cut (bits T) (n+1)) r = seen (cut (bits T) n) r := by
  ext u
  rw [seen_iff,seen_iff]
  have he : T.val u = true → encode u ≠ n := by
    rintro hp rfl
    simp [bits,node,hp] at h
  grind

def Positive (T : Trees) (i : ℕ) := 0 < i ∧ bits T i = true

theorem unbounded (T : Trees) (n : ℕ) : ∃ i, n < i ∧ Positive T i := by
  obtain ⟨u,hu,ht⟩ := T.property.2 (n+1)
  have hi := length_le_encode u
  exact ⟨encode u,by omega,by omega,by simp [bits,node,ht]⟩

def next (T : Trees) (n : ℕ) := by
  classical
  exact Nat.find (unbounded T n)

theorem next_spec (T : Trees) (n : ℕ) :
    n < next T n ∧ Positive T (next T n) := by
  classical
  exact Nat.find_spec (unbounded T n)

theorem next_min (T : Trees) (n : ℕ) {i : ℕ} (hn : n < i) (hi : Positive T i) :
    next T n ≤ i := by
  classical
  exact Nat.find_min' (unbounded T n) ⟨hn,hi⟩

def active (T : Trees) : ℕ → ℕ
  | 0 => 0
  | n+1 => next T (active T n)

theorem active_increasing (T : Trees) : StrictMono (active T) :=
  strictMono_nat_of_lt_succ fun n => (next_spec T (active T n)).1

theorem active_pos (T : Trees) (n : ℕ) : Positive T (active T (n+1)) :=
  (next_spec T (active T n)).2

theorem enumerates (T : Trees) {i : ℕ} : Positive T i ↔ ∃ k, active T (k+1) = i := by
  classical
  refine ⟨fun h => ?_,?_⟩
  · have hm : ∃ k, i ≤ active T k := ⟨i,(active_increasing T).id_le _⟩
    have hh := Nat.find_spec hm
    have hpos : Nat.find hm ≠ 0 := by
      intro he
      rw [he,active] at hh
      exact h.1.not_ge hh
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have hprev : active T k < i :=
      lt_of_not_ge (Nat.find_min hm (by omega : k < Nat.find hm))
    rw [hk] at hh
    exact ⟨k,le_antisymm (next_min T (active T k) hprev h) hh⟩
  · rintro ⟨k,rfl⟩;exact active_pos T k

theorem observed_at (T : Trees) (k r : ℕ) (u : List ℕ) :
    u ∈ seen (cut (bits T) (active T k + 1)) r ↔
      u.length = r+1 ∧ ∃ t < k, node (active T (t+1)) = u := by
  rw [seen_iff]
  constructor
  · rintro ⟨hl,ht,hk⟩
    have hu := length_le_encode u
    have h : Positive T (encode u) := ⟨by omega,by simp [bits,node,ht]⟩
    obtain ⟨t,he⟩ := (enumerates T).mp h
    have hle := (active_increasing T).le_iff_le.mp (he.trans_le (Nat.le_of_lt_succ hk))
    exact ⟨hl,t,by omega,by rw [he];simp [node]⟩
  · rintro ⟨hl,t,ht,rfl⟩
    refine ⟨hl,(active_pos T t).2,?_⟩
    rw [encode_node]
    exact Nat.lt_succ_of_le ((active_increasing T).monotone ht)

theorem branch_readback (T : Trees) : HasBranch T ↔
    ∃ g : ℕ → Branch.Vector, (∀ r, ∃ k, Visible (cut (bits T) (active T k+1)) r (g r)) ∧
    (∀ r t, r ≤ t → rho r (g t) = g r) ∧ ∀ r, parity (g r) = 1 := by
  rw [← odd_iff]
  have hv (r : ℕ) (g : Branch.Vector) :
      Level T r g ↔ ∃ k, Visible (cut (bits T) (active T k+1)) r g := by
    rw [level_iff]
    exact ⟨fun ⟨n,h⟩ => ⟨n,visible_mono T
      (((active_increasing T).id_le n).trans (Nat.le_succ _)) h⟩,fun ⟨k,h⟩ => ⟨_,h⟩⟩
  unfold OddThread
  simp_rw [hv]
end ToralAbC.Nested.History

namespace ToralAbC.Nested.History
open Encodable Symbolic Branch
def first (T : Trees) := node (active T 1)
def second (T : Trees) := node (active T 2)

theorem nth_length (T : Trees) (i : ℕ) (hi : Positive T i) :
    0 < (node i).length := by
  by_contra! hn
  have h : node i = [] := List.length_eq_zero_iff.mp (by omega)
  have he := encode_node i
  rw [h,encode_list_nil] at he
  exact hi.1.ne he

theorem earlier (T : Trees) (i : ℕ) (hi : Positive T i)
    (r : ℕ) (hr : 0 < r) (hl : r < (node i).length) :
    Positive T (encode ((node i).take r)) ∧ encode ((node i).take r) < i := by
  have h := length_le_encode ((node i).take r)
  rw [List.length_take,min_eq_left hl.le] at h
  have hp := prefix_mem hi.2 r
  exact ⟨⟨by omega,by simpa [bits,node] using hp⟩,(prefix_before _ _ hl).trans_eq (encode_node _)⟩

theorem first_length (T : Trees) : (first T).length = 1 := by
  have h := active_pos T 0
  have hp := nth_length T _ h
  change (node (active T (0+1))).length = 1
  by_contra hn
  obtain ⟨hh,hlt⟩ := earlier T _ h 1 (by decide) (by omega)
  exact hlt.not_ge (next_min T (active T 0) hh.1 hh)

theorem distinct (T : Trees) : first T ≠ second T :=
  fun he => (by decide : 1 ≠ (2:ℕ)) ((active_increasing T).injective (node_injective he))

theorem cases_two (T : Trees) :
    (second T).length = 1 ∨
      ((second T).length = 2 ∧ (second T).take 1 = first T) := by
  have h := active_pos T 1
  have hp := nth_length T _ h
  have he (r : ℕ) (hr : 0 < r) (hl : r < (second T).length) :
      (second T).take r = first T := by
    obtain ⟨h₁,h₂⟩ := earlier T _ h r hr hl
    obtain ⟨k,hk⟩ := (enumerates T).mp h₁
    have ht := (active_increasing T).lt_iff_lt.mp (hk.trans_lt h₂)
    have h0 : k = 0 := by omega
    rw [h0] at hk
    unfold first second
    rw [hk]
    simp [node]
  change 0 < (second T).length at hp
  by_cases hn : (second T).length = 1
  · exact Or.inl hn
  refine Or.inr ⟨?_,he 1 (by decide) (by omega)⟩
  by_contra hne
  have hh := congrArg List.length (he 2 (by decide) (by omega))
  rw [List.length_take,first_length] at hh
  omega

theorem visible_first (T : Trees) :
    seen (cut (bits T) (active T 1+1)) 0 = {first T} := by
  ext u
  rw [observed_at,Finset.mem_singleton]
  constructor
  · rintro ⟨_,t,ht,rfl⟩
    rw [show t=0 by omega];rfl
  · rintro rfl
    exact ⟨first_length T,0,by decide,rfl⟩

theorem visible_second (T : Trees) (r : ℕ) (u : List ℕ) :
    u ∈ seen (cut (bits T) (active T 2+1)) r ↔
      u.length = r+1 ∧ (u = first T ∨ u = second T) := by
  rw [observed_at]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨t,ht,rfl⟩
    interval_cases t
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
end ToralAbC.Nested.History

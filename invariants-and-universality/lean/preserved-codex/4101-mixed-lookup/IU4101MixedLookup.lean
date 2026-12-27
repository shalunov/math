import IU4101ThirdTopPlacement

open IU16410 IU823FO IU4101ADRecoding
open IU4101OrderedNumericWords IU4101TwoSortStage IU4101LookupBank IU4101LookupSeparation
open IU4101FirstSuccessorRestriction IU4101DualSuccessorPlacement Classical
noncomputable section
namespace IU4101MixedLookup
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4500000
set_option maxRecDepth 9800
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem append_index_cases (a b : N M) : ∀ k : N M, k < plus a b →
    k < a ∨ ∃ j : N M, j < b ∧ k = plus a j := by
  apply IU823FO.D.ind (r:=fun b => ∀ k : N M, k < plus a b →
    k < a ∨ ∃ j : N M, j < b ∧ k = plus a j) _ _ _ b
  · apply IU823FO.D.allN
    let b := (Num.norm (V.root M)).up
    let k := Num.norm (V.last (base M))
    refine (k.lt ((Num.const a).add b)).imp ((k.lt (Num.const a)).or ?_)
    apply IU823FO.D.exN
    let j := Num.norm (V.last (base M).up)
    exact (j.lt b.up).and (k.up.eq ((Num.const a).add j))
  · rw [plus_zero_right]
    exact fun k hk => .inl hk
  · intro n h k kh
    rw [plus_succ_right] at kh
    rcases ltS.mp kh with eq|lt
    · exact .inr ⟨n,next _,eq⟩
    · rcases h k lt with p|⟨j,e,r⟩
      · exact .inl p
      · exact .inr ⟨j,IU823FO.trans e (next _),r⟩

theorem distinct_symm {a b : N M} (h : DistinctWords a b) : DistinctWords b a := by
  rcases h with ne|⟨i,ha,hb,ne⟩
  · exact .inl ne.symm
  · exact .inr ⟨i,hb,ha,ne.symm⟩

theorem append_pattern_left (a b : N M) {k : N M} (h : k < lo a) :
    pattern (append a b) k = pattern a k := by
  unfold pattern
  rw [(append_left a b).2 _ h]

theorem append_pattern_right (a b : N M) {k : N M} (h : k < lo b) :
    pattern (append a b) (plus (lo a) k) = pattern b k := by
  unfold pattern
  rw [append_read_right _ _ h]

/-- A single actual fresh index of the original uniform lookup realizes
    both finite demand lists simultaneously. Bounds and output reads
    are preserved even for nonstandard finite lists. -/
theorem mixed_lookup (table : Real M) (actual : UniformLookup table)
    (a b part bound : N M)
    (va : ∀ i : N M, i < lo a → Variable (pattern a i))
    (vb : ∀ i : N M, i < lo b → Variable (pattern b i))
    (aa : ∀ i j : N M, i < lo a → j < lo a → i ≠ j → DistinctWords (pattern a i) (pattern a j))
    (bb : ∀ i j : N M, i < lo b → j < lo b → i ≠ j → DistinctWords (pattern b i) (pattern b j))
    (ab : ∀ i j : N M, i < lo a → j < lo b → DistinctWords (pattern a i) (pattern b j)) :
    ∃ m : N M, lo m = part ∧ bound < m ∧
      (∀ i : N M, i < lo a → bit table (address a m i) = desired a i) ∧
      ∀ i : N M, i < lo b → bit table (address b m i) = desired b i := by
  let w := append a b
  have len : lo w = plus (lo a) (lo b) := IU4101OrderedNumericWords.append_length a b
  have split (i : N M) (h : i < lo w) := append_index_cases (lo a) (lo b) i (len ▸ h)
  have left (i : N M) (h : i < lo a) : pattern w i = pattern a i := append_pattern_left a b h
  have right (i : N M) (h : i < lo b) : pattern w (plus (lo a) i) = pattern b i :=
    append_pattern_right a b h
  have v (i : N M) (h : i < lo w) : Variable (pattern w i) := by
    rcases split i h with ha|⟨j,hb,rfl⟩
    · rw [left i ha]
      exact va i ha
    · rw [right j hb]
      exact vb j hb
  have u (i j : N M) (ih : i < lo w) (jh : j < lo w) (ne : i ≠ j) :
      DistinctWords (pattern w i) (pattern w j) := by
    rcases split i ih with ia|⟨k,kb,rfl⟩ <;> rcases split j jh with ja|⟨l,lb,rfl⟩
    · rw [left _ ia,left _ ja]
      exact aa i j ia ja ne
    · rw [left _ ia,right _ lb]
      exact ab i l ia lb
    · rw [right _ kb,left _ ja]
      exact distinct_symm (ab j k ja kb)
    · rw [right _ kb,right _ lb]
      exact bb k l kb lb (fun e => ne (congrArg (plus (lo a)) e))
  obtain ⟨m,mp,mb,h⟩ := actual w part bound v u
  refine ⟨m,mp,mb,?_,?_⟩
  · intro i hi
    have k := h i (tll hi (append_left a b).1)
    unfold address desired at k ⊢
    rw [left _ hi,show look w i = look a i from (append_left a b).2 _ hi] at k
    exact k
  · intro i hi
    have wi : plus (lo a) i < lo w := len.symm ▸ plus_strict_right _ hi
    have k := h _ wi
    unfold address desired at k ⊢
    rw [right _ hi,show look w (plus (lo a) i) = look b i from append_read_right _ _ hi] at k
    exact k

end IU4101MixedLookup

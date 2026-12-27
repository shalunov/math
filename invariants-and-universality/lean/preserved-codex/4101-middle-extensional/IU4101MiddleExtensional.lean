import IU4101MiddleLabel
import IU4101TwoSortSemantics

open IU16410 IU823FO IU4101ADRecoding IU4101TwoSortStage IU4101FirstSuccessorAlphabet
open IU4101FirstSuccessorRecords IU4101BottomRecords IU4101TypedWords IU4101OrderedNumericWords
open IU4101MiddleLabel IU4101TwoSortSemantics Classical
noncomputable section
namespace IU4101MiddleExtensional
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 16000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

/-- Semantic alignment of two actual ordered words over potentially
    differently numbered raw alphabets. -/
def Cross (f g : N M → M.obj) (u v : N M) :=
  lo u = lo v ∧ ∀ k : N M, k < lo u → f (look u k) = g (look v k)

theorem cross_code {f g : N M → M.obj} (df : LinearCode f) (dg : LinearCode g)
    {u v : Γ → N M} (du : Num A u) (dv : Num A v) :
    IU823FO.D A (fun t => Cross f g (u t) (v t)) := by
  refine (du.lo.eq dv.lo).and ?_
  apply IU823FO.D.allN
  let k := Num.norm (V.last A)
  exact (k.lt du.up.lo).imp ((df (du.up.look k)).eq (dg (dv.up.look k)))

theorem Cross.snoc {f g : N M → M.obj} {u v a b : N M} (h : Cross f g u v) (e : f a = g b) :
    Cross f g (snoc u a) (snoc v b) := by
  refine ⟨by rw [snoc_len,snoc_len,h.1],?_⟩
  intro k hk
  rw [snoc_len] at hk
  rcases ltS.mp hk with rfl|hk
  · rw [snoc_read_last,h.1,snoc_read_last,e]
  · rw [snoc_read_old _ _ hk,snoc_read_old _ _ (h.1 ▸ hk)]
    exact h.2 _ hk

theorem Cross.append {f g : N M → M.obj} (df : LinearCode f) (dg : LinearCode g)
    {u v a b : N M} (h : Cross f g u v) (hh : Cross f g a b) :
    Cross f g (append u a) (append v b) := by
  have r (n : N M) : n ≤ lo a → Cross f g (appendPrefix u a n) (appendPrefix v b n) := by
    apply IU823FO.D.ind (r:=fun n => n ≤ lo a → Cross f g (appendPrefix u a n) (appendPrefix v b n)) _ _ _ n
    · let n := Num.norm (V.root M)
      exact (n.le (Num.const (lo a))).imp (cross_code df dg
        (append_prefix_code (Num.const u) (Num.const a) n) (append_prefix_code (Num.const v) (Num.const b) n))
    · intro _
      rw [append_prefix_zero,append_prefix_zero]
      exact h
    · intro n ih hn
      rw [append_prefix_succ,append_prefix_succ]
      exact (ih (le_of_lt (Sle.mp hn))).snoc (hh.2 _ (Sle.mp hn))
  unfold IU4101OrderedNumericWords.append
  rw [← hh.1]
  exact r _ (IU823FO.refl _)

theorem symbol_linear (z i D : M.obj) : LinearCode (symbolAt z i D) :=
  fun k => symbol_at_code (V.const z) (V.const i) (V.const D) k

theorem semantic_of_upper_eq {z i D U : M.obj} {a b : N M}
    (h : upperWord z i D a = upperWord z i U b) :
    Cross (symbolAt z i D) (symbolAt z i U) a b := ⟨upper_word_length h,fun _ k => upper_word_read_eq h k⟩

theorem upper_eq_of_semantic {z i D U : M.obj} {a b : N M}
    (h : Cross (symbolAt z i D) (symbolAt z i U) a b) : upperWord z i D a = upperWord z i U b := by
  apply IU311Internal.On.ext (h.1 ▸ (upper_word_spec z i D a).1.1) (upper_word_spec z i U b).1.1
  intro n ln
  let k : N M := ⟨n,IU311Internal.bounded_nat (lo b) n ln⟩
  have ka : k < lo a := h.1.symm ▸ ln
  rw [(upper_word_spec z i D a).2 n ka,(upper_word_spec z i U b).2 n ln,show asN M n = k from asN_v k]
  exact h.2 k ka

private theorem marker_exact_value (z i D : M.obj) (t : N M) :
    symbolAt z i D (markerIndex t) = markerSymbol (nameAt z D (lo t)).v := by
  unfold markerIndex symbolAt
  simp [sn]

theorem triple_fields {z i D U : M.obj} {a b : N M} (h : tripleAt z i D a = tripleAt z i U b) :
    (nameAt z D (lo a)).v = (nameAt z U (lo b)).v ∧ stamp a = stamp b ∧
      upperWord z i D (wordOf a) = upperWord z i U (wordOf b) := by
  obtain ⟨key,p⟩ := op_inj h
  obtain ⟨s,w⟩ := op_inj p
  exact ⟨key,N.ext s,w⟩

theorem chunk_cross {z i D U : M.obj} {a b : N M} (h : tripleAt z i D a = tripleAt z i U b) :
    Cross (symbolAt z i D) (symbolAt z i U) (chunk a) (chunk b) := by
  have h' := triple_fields h
  have zero : Cross (symbolAt z i D) (symbolAt z i U) (0 : N M) (0 : N M) :=
    ⟨rfl,fun j jh => False.elim (lt0 j (lo_zero (M:=M) ▸ jh))⟩
  have marker : symbolAt z i D (markerIndex a) = symbolAt z i U (markerIndex b) := by
    rw [marker_exact_value,marker_exact_value,h'.1]
  exact (zero.snoc marker).append (symbol_linear z i D) (symbol_linear z i U) (semantic_of_upper_eq h'.2.2)

theorem middle_cross {z i D U : M.obj} {a b : N M}
    (h : packedRecord z i D a = packedRecord z i U b) :
    label a = label b ∧ Cross (symbolAt z i D) (symbolAt z i U) (middleWord a) (middleWord b) := by
  obtain ⟨m,ws⟩ := op_inj h
  obtain ⟨hw,ht⟩ := op_inj ws
  have hw : upperWord z i D (main a) = upperWord z i U (main b) := hw
  have ht : tripleWord z i D (rest a) = tripleWord z i U (rest b) := ht
  have len := triple_word_length ht
  have each (k : N M) (hk : k < lo (rest a)) :=
    triple_fields (triple_word_read_eq ht hk)
  have stamp_eq : stamps a = stamps b := by
    have inside (x : N M) : Inside (fun k => cp (stamp (triple x k)) (lo (wordOf (triple x k)))) := by
      let t := (Num.const (rest x)).look (Num.norm (V.root M))
      exact graph_exists (t.hi.lo.cp t.hi.hi.lo)
    unfold stamps
    rw [← len]
    apply IU4101Dictionary.tab_same (inside a) (inside b)
    intro k hk
    unfold triple
    rw [(each k hk).2.1,upper_word_length (each k hk).2.2]
  have lab : label a = label b := by
    unfold label
    rw [N.ext m,upper_word_length hw,stamp_eq]
  have front_alignment (n : N M) : n ≤ lo (rest a) →
      Cross (symbolAt z i D) (symbolAt z i U) (front a n) (front b n) := by
    apply IU823FO.D.ind (r:=fun n => n ≤ lo (rest a) →
      Cross (symbolAt z i D) (symbolAt z i U) (front a n) (front b n)) _ _ _ n
    · let n := Num.norm (V.root M)
      exact (n.le (Num.const (lo (rest a)))).imp
        (cross_code (symbol_linear z i D) (symbol_linear z i U)
          (front_code (Num.const a) n) (front_code (Num.const b) n))
    · intro _
      rw [front_zero,front_zero]
      exact semantic_of_upper_eq hw
    · intro k ih kh
      have lt := Sle.mp kh
      rw [front_succ,front_succ]
      exact (ih (le_of_lt lt)).append (symbol_linear z i D) (symbol_linear z i U)
        (chunk_cross (triple_word_read_eq ht lt))
  refine ⟨lab,?_⟩
  unfold middleWord
  rw [←len]
  exact front_alignment _ (IU823FO.refl _)

end IU4101MiddleExtensional

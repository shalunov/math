import IU632Prefix
import IU632Tree

/-! One step of the block construction. Each state records two input bounds,
a common word, an output bound and the last split. -/
namespace InvariantsUniversality.Chapter6.InternalJ.Blocks
open IU823FO IU823FO.TraceP Classical
noncomputable section
universe u
variable {M : Model.{u}} {H : Real M → Real M} {a b : N M}
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

def pack (n m u k j : N M) := cp (cp n m) (cp (cp u k) j)
def left (a : N M) := lo (lo a)
def mid (a : N M) := hi (lo a)
def word (a : N M) := lo (lo (hi a))
def bound (a : N M) := hi (lo (hi a))
def cutAt (a : N M) := hi (hi a)

def Good (H : Real M → Real M) (a : N M) :=
  left a ≤ mid a ∧ UniformTail H (left a) (mid a) (word a) (bound a)

def Common (a : N M) (x : Real M) :=
  ∀ i, left a ≤ i → i < mid a → bit x i = bool (look (word a) i)

def Fits (a b : N M) (x : Real M) :=
  Common a x ∧ (∀ i, mid a ≤ i → i < left b → bit x i = bit x (mid a)) ∧ Common b x

/-- The output block depends on just the value at the current binary choice.
The two versions agree until the specified split and then disagree. -/
def Locked (H : Real M → Real M) (a b : N M) :=
  ∀ x y : Real M, Fits a b x → Fits a b y →
    (∀ j, bound a ≤ j → j < cutAt b → bit (H x) j = bit (H y) j) ∧
    (bit (H x) (cutAt b) = bit (H y) (cutAt b) ↔ bit x (mid a) = bit y (mid a)) ∧
    (bit x (mid a) = bit y (mid a) → ∀ j, bound a ≤ j → j < bound b →
      bit (H x) j = bit (H y) j)

def Extends (H : Real M → Real M) (a b : N M) :=
  Good H b ∧ mid a < left b ∧ bound a ≤ cutAt b ∧ cutAt b < bound b ∧ Locked H a b

def start (M : Model.{u}) : N M := pack 0 0 0 0 0

theorem initial (H : Real M → Real M) : Good H (start M) := by
  simp only [Good, start, left, mid, word, bound, pack, lo_cp, hi_cp]
  refine ⟨refl _, ?_⟩
  intro x y _ e
  rw [Real.by_bit (r := x) (s := y) (fun i => e i (zle _))]
  exact fun _ _ => rfl

/-- Replace everything from the cut onward by an internal real. -/
private def blend (n : N M) (x y : Real M) :=
  tape (fun i => if i < n then bit x i else bit y i)

private theorem blend_bit (n : N M) (x y : Real M) (i : N M) :
    bit (blend n x y) i = if i < n then bit x i else bit y i := by
  have d : Inside (fun i => if i < n then bit x i else bit y i) := by
    rw [← (bitIn x).graph.fun_eq, ← (bitIn y).graph.fun_eq]
    apply graph_exists
    fd
  rw [blend, d.bit_tape]
  split <;> exact bit_bool _ _

def constant (e : N M) : Real M := tape fun _ => e

theorem constant_bit (e i : N M) : bit (constant e) i = bool e :=
  (graph_exists (t := fun _ => e) (Num.const _)).bit_tape i

private def repeatWord (u : N M) := tape (fun i => look u i)

private theorem repeat_bit (u i : N M) : bit (repeatWord u) i = bool (look u i) :=
  (graph_exists (t := fun k => look u k) (by fw)).bit_tape i

private def ray (a e : N M) := blend (mid a) (repeatWord (word a)) (constant e)

private theorem ray_bit (a e i : N M) :
    bit (ray a e) i = if i < mid a then bool (look (word a) i) else bool e := by
  rw [ray, blend_bit, repeat_bit, constant_bit]

private theorem divergence (he : Reduces H) (a : N M) :
    ∃ j, Least (fun j => bound a ≤ j ∧ bit (H (ray a 0)) j ≠ bit (H (ray a 1)) j) j := by
  apply least_exists
  · rw [← (bitIn (H (ray a 0))).graph.fun_eq, ← (bitIn (H (ray a 1))).graph.fun_eq]
    fd
  apply Classical.byContradiction
  intro h
  have eq : E0 (H (ray a 0)) (H (ray a 1)) :=
    ⟨bound a, fun j hj => Classical.byContradiction fun e => h ⟨j, hj, e⟩⟩
  obtain ⟨n, hn⟩ := (he _ _).mp eq
  have e := hn (plus n (mid a)) (leP _ _)
  rw [ray_bit, ray_bit, ite_eq_right (nlt (leQ _ _)), ite_eq_right (nlt (leQ _ _)),
    b0, b1] at e
  exact nz e.symm

private theorem both (hc : Cont H) (f : N M → Real M) (k : N M) :
    ∃ m, ∀ e, e = 0 ∨ e = 1 → ∀ y, Ag (f e) y m → Ag (H (f e)) (H y) k := by
  obtain ⟨i, hi⟩ := hc (f 0) k
  obtain ⟨j, hj⟩ := hc (f 1) k
  refine ⟨plus i j, ?_⟩
  rintro _ (rfl|rfl) y h
  · exact hi y fun t ht => h t (tll ht (leP _ _))
  · exact hj y fun t ht => h t (tll ht (leQ _ _))

private theorem locked {f : N M → Real M}
    (hd : Least (fun j => bound a ≤ j ∧ bit (H (ray a 0)) j ≠ bit (H (ray a 1)) j) (cutAt b))
    (old : ∀ x, Fits a b x → ∀ j, bound a ≤ j → j ≤ cutAt b →
      bit (H x) j = bit (H (ray a (bit x (mid a)))) j)
    (new : ∀ x, Fits a b x → ∀ j, bound a ≤ j → j < bound b →
      bit (H x) j = bit (H (f (bit x (mid a)))) j) : Locked H a b := by
  intro x y hx hy
  refine ⟨?_, ?_, ?_⟩
  · intro j hkj hj
    have same : bit (H (ray a 0)) j = bit (H (ray a 1)) j :=
      Classical.byContradiction fun ne => hd.2 j hj ⟨hkj, ne⟩
    rw [old x hx j hkj (.inr hj), old y hy j hkj (.inr hj)]
    rcases bit_cases x (mid a) with e|e <;> rcases bit_cases y (mid a) with u|u <;>
      rw [e, u] <;> first | exact same | exact same.symm
  · rw [old x hx _ hd.1.1 (refl _), old y hy _ hd.1.1 (refl _)]
    refine ⟨?_, fun h => by rw [h]⟩
    rcases bit_cases x (mid a) with e|e <;> rcases bit_cases y (mid a) with u|u <;>
      rw [e, u] <;> intro h
    · rfl
    · exact (hd.1.2 h).elim
    · exact (hd.1.2 h.symm).elim
    · rfl
  · intro e j low high
    rw [new x hx j low high, new y hy j low high, e]

/-- After a split, put the next common word on both rays. -/
private def testRay (a l v e : N M) := blend l (ray a e) (repeatWord v)

private theorem fit_bits {l m v k j : N M} {x : Real M}
    (hx : Fits a (pack l m v k j) x) (i : N M) (hi : left a ≤ i) (hm : i < m) :
    bit (testRay a l v (bit x (mid a))) i = bit x i := by
  simp only [Fits, Common, left, mid, word, pack, lo_cp, hi_cp] at hx
  rw [testRay, blend_bit]
  rcases split_lt i l with e|e
  · rw [ite_eq_left e, ray_bit]
    rcases split_lt i (mid a) with u|u
    · rw [ite_eq_left u]; exact (hx.1 i hi u).symm
    · rw [ite_eq_right (nlt u), bit_bool]; exact (hx.2.1 i u e).symm
  · rw [ite_eq_right (nlt e), repeat_bit]
    exact (hx.2.2 i e hm).symm

/-- Uniform tail agreement removes the earlier prefix from the continuity bound. -/
private theorem past {x y : Real M} {k m : N M}
    (ha : Good H a) (hx : Common a x)
    (cont : ∀ z, Ag y z m → Ag (H y) (H z) k)
    (eq : ∀ i, left a ≤ i → i < m → bit y i = bit x i) :
    ∀ j, bound a ≤ j → j < k → bit (H x) j = bit (H y) j := by
  let z := blend (left a) y x
  have ez (i) (hi : left a ≤ i) : bit x i = bit z i := by
    unfold z
    rw [blend_bit, ite_eq_right (nlt hi)]
  have yz : Ag y z m := by
    intro i him
    rcases split_lt i (left a) with e|e
    · unfold z
      rw [blend_bit, ite_eq_left e]
    · exact (eq i e him).trans (ez i e)
  exact fun j low high => (ha.2 x z hx ez j low).trans (cont z yz j high).symm

/-- First choose an output disagreement. Continuity preserves it after refining
the common input tail. Continuity a second time fixes the full output block. -/
theorem extend (hc : Cont H) (he : Reduces H) (hu : TailRefine H)
    (ha : Good H a) : ∃ b, Extends H a b := by
  obtain ⟨j, hd⟩ := divergence he a
  obtain ⟨d, h₀⟩ := both hc (ray a) (S j)
  let l := plus (S (mid a)) d
  obtain ⟨m, v, k, hl, hv⟩ := hu l
  let K := plus (S j) k
  have hj : j < K := Sle.mp (leP _ _)
  obtain ⟨w, h₁⟩ := both hc (testRay a l v) K
  let m' := plus m w
  let b := pack l m' v K j
  have hb : Good H b := by
    simp only [Good, b, left, mid, word, bound, pack, lo_cp, hi_cp]
    refine ⟨ll hl (leP _ _), fun x y hx eq i hi => ?_⟩
    exact hv x y (fun t ht ht' => hx t ht (tll ht' (leP _ _))) eq i (ll (leQ _ _) hi)
  refine ⟨b, hb, ?_, ?_, ?_, ?_⟩
  · simp only [b, left, pack, lo_cp]
    exact Sle.mp (leP _ _)
  · simpa only [b, cutAt, pack, hi_cp] using hd.1.1
  · simpa only [b, bound, cutAt, pack, lo_cp, hi_cp] using hj
  have fixed (x) (hx : Fits a b x) :
      ∀ t, bound a ≤ t → t < K →
        bit (H x) t = bit (H (testRay a l v (bit x (mid a)))) t := by
    apply past ha hx.1 (h₁ _ (bit_cases x (mid a)))
    exact fun i hi hiw => fit_bits hx i hi (tll hiw (leQ _ _))
  apply locked (f := testRay a l v)
  · simpa only [b, cutAt, pack, hi_cp] using hd
  · intro x hx t ht ht'
    simp only [b, cutAt, pack, hi_cp] at ht'
    rw [fixed x hx t ht (llt ht' hj)]
    symm
    apply h₀ _ (bit_cases x (mid a)) _ _ t (ltS.mpr ht')
    intro i hi
    rw [testRay, blend_bit, ite_eq_left (tll hi (leQ _ _))]
  · simpa only [b, bound, pack, lo_cp, hi_cp] using fixed

end
end InvariantsUniversality.Chapter6.InternalJ.Blocks

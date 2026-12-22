module
public import BandCover14
public import EnumerableCurve14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Uniform.Ruled
open Geo
variable {n m : ℕ}
def blend (lo hi : Fin n → Option (Fin m)) (H : ℝ) (z : Space m) (t : ℝ) : Space n :=
  fun j => ((1-t)*slot z (lo j) + t*slot z (hi j))/H

def good (lo hi : Fin n → Option (Fin m)) (H : ℝ) (z : Space m) : Set ℝ :=
  {t | t ∈ Icc (0:ℝ) 1 ∧ inBox (blend lo hi H z t)}

def orient (s : Bool) (t : ℝ) := if s then -t else t
theorem orient_twice (s : Bool) (t : ℝ) : orient s (orient s t) = t := by cases s <;> simp [orient]
def tag (H : ℝ) (z : Space m) : Option (Fin m) → ℝ := fun i => i.elim H z

def cutRel (lo hi : Fin n → Option (Fin m)) (s : Bool)
    (d : Option (Fin m) → ℝ) (_ t : ℝ) :=
  orient s t ∈ good lo hi (d none) (d ∘ some)
def endArg (lo hi : Fin n → Option (Fin m)) (s : Bool) (H : ℝ) (z : Space m) :=
  orient s (first (cutRel lo hi s) (tag H z) 0)
def endpoint (lo hi : Fin n → Option (Fin m)) (s : Bool) (H : ℝ) (z : Space m) :=
  blend lo hi H z (endArg lo hi s H z)

theorem good_compact (lo hi : Fin n → Option (Fin m)) (H : ℝ) (z : Space m) :
    IsCompact (good lo hi H z) := by
  have hk (j : Fin n) : IsClosed {t : ℝ | |blend lo hi H z t j| ≤ 1} := by
    apply isClosed_le _ continuous_const
    unfold blend
    fun_prop
  have hc : IsClosed {t | inBox (blend lo hi H z t)} := by
    simpa only [← ofPred_forall,inBox] using isClosed_iInter hk
  exact isCompact_Icc.inter_right hc

theorem least_end {lo hi : Fin n → Option (Fin m)} {H : ℝ} {z : Space m}
    (h : (good lo hi H z).Nonempty) : IsLeast (good lo hi H z) (endArg lo hi false H z) := by
  obtain ⟨l,hl⟩ := (good_compact lo hi H z).exists_isLeast h
  have h' : IsLeast {v | cutRel lo hi false (tag H z) 0 v} l := hl
  simpa [endArg,orient,first_least h'] using hl

theorem greatest_end {lo hi : Fin n → Option (Fin m)} {H : ℝ} {z : Space m}
    (h : (good lo hi H z).Nonempty) : IsGreatest (good lo hi H z) (endArg lo hi true H z) := by
  obtain ⟨l,hl⟩ := (good_compact lo hi H z).exists_isGreatest h
  have h' : IsLeast {v | cutRel lo hi true (tag H z) 0 v} (-l) := by
    constructor
    · simpa [cutRel,orient,tag,Function.comp_def] using hl.1
    intro x hx
    have hX : -x ∈ good lo hi H z := hx
    linarith [hl.2 hX]
  simpa [endArg,orient,first_least h'] using hl

/-- The slice of a segment by the scaled unit cube is bracketed by
bounded, simultaneous endpoint values, even for a singleton or zero scale. -/
theorem clipped {lo hi : Fin n → Option (Fin m)} {H t : ℝ} {z : Space m}
    (h : t ∈ good lo hi H z) :
    (∀ s, inBox (endpoint lo hi s H z)) ∧ ∃ v ∈ Icc (0:ℝ) 1, ∀ j,
      (1-v)*endpoint lo hi false H z j + v*endpoint lo hi true H z j = blend lo hi H z t j := by
  have L := least_end (show (good lo hi H z).Nonempty from ⟨t,h⟩)
  have R := greatest_end (show (good lo hi H z).Nonempty from ⟨t,h⟩)
  refine ⟨fun s => ?_,?_⟩
  · cases s
    · exact L.1.2
    exact R.1.2
  let l := endArg lo hi false H z
  let r := endArg lo hi true H z
  have hl : l ≤ t := L.2 h
  have hr : t ≤ r := R.2 h
  rcases (hl.trans hr).eq_or_lt with e|e
  · have et : t = l := by linarith
    refine ⟨0,by simp,?_⟩
    intro j
    simp [et,l,endpoint]
  let v := (t-l)/(r-l)
  have hp : 0 < r-l := sub_pos.mpr e
  have hvr : v*(r-l) = t-l := div_mul_cancel₀ _ hp.ne'
  refine ⟨v,⟨div_nonneg (sub_nonneg.mpr hl) hp.le,(div_le_one hp).mpr (by linarith)⟩,?_⟩
  intro j
  change (1-v)*(((1-l)*slot z (lo j)+l*slot z (hi j))/H) +
    v*(((1-r)*slot z (lo j)+r*slot z (hi j))/H) =
    ((1-t)*slot z (lo j)+t*slot z (hi j))/H
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  congr 1
  linear_combination (slot z (hi j)-slot z (lo j)) * hvr

variable {b : Bool} {α I : Type} {U : Set (α → ℂ)}

theorem mul_term {a d : α → ℝ} (ha : T b U a) (hd : T b U d) :
    T b U (fun z => a z * d z) := by simpa only [T,Complex.ofReal_mul] using ha.mul hd
theorem add_term {a d : α → ℝ} (ha : T b U a) (hd : T b U d) :
    T b U (fun z => a z + d z) := by simpa only [T,Complex.ofReal_add] using ha.add hd
theorem slot_term (q : Option (Fin m)) {z : α → Space m} (hz : V b U z) :
    T b U (fun a => slot (z a) q) := by cases q with
  | none => exact c 0
  | some j => exact hz j
theorem orient_term (s : Bool) {t : α → ℝ} (ht : T b U t) :
    T b U (fun a => orient s (t a)) := by
  cases s
  · exact ht
  simpa [orient] using sub (c 0) ht
theorem blend_terms (lo hi : Fin n → Option (Fin m)) {H t : α → ℝ} {z : α → Space m}
    (hH : T b U H) (hz : V b U z) (ht : T b U t) : V b U (fun a => blend lo hi (H a) (z a) (t a)) := by
  intro j
  exact div (add_term (mul_term (sub (c 1) ht) (slot_term (lo j) hz))
    (mul_term ht (slot_term (hi j) hz))) hH
theorem cutRel_form (lo hi : Fin n → Option (Fin m)) (s : Bool) : Rel b (cutRel lo hi s) := by
  intro α U d _ t hd _ ht
  let ht' := orient_term s ht
  have hb : Form b U (fun a => orient s (t a) ∈ Icc (0:ℝ) 1) :=
    ((lt ht' (c 0)).neg.conj (lt (c 1) ht').neg).congr fun _ => by simp
  exact hb.conj (box_form (blend_terms lo hi (hd none) (fun j => hd (some j)) ht'))
theorem endpoint_graph (lo hi : Fin n → Option (Fin m)) (s : Bool)
    {H y : α → ℝ} {z : α → Space m} (hH : T b U H) (hz : V b U z)
    (hy : T b U y) (j : Fin n) :
    Form b U (fun a => endpoint lo hi s (H a) (z a) j = y a) := by
  have htag : V b U (fun a => tag (H a) (z a)) := by
    intro q
    cases q with
    | none => exact hH
    | some i => exact hz i
  apply plug (first_form (b := b) (R := cutRel lo hi s) (cutRel_form lo hi s)) htag (c 0)
    (fun a v => blend lo hi (H a) (z a) (orient s v) j = y a)
  exact eq (blend_terms lo hi (w hH) (wv hz) (orient_term s (fresh b _)) j) (w hy)

theorem plug_curve {f : (I → ℝ) → ℝ → Space m} (hf : Curve b f) {x : α → I → ℝ} {t : α → ℝ}
    (hx : V b U x) (ht : T b U t) (P : α → Space m → Prop)
    (hp : Form b (extra U m) (fun a => P a.1 (Local.readV a.2))) :
    Form b U (fun a => P a (f (x a) (t a))) := by
  apply (exV (fun a z => (∀ j, f (x a) (t a) j = z j) ∧ P a z)
    ((Form.all _ (fun j => hf j (fun i => old (hx i) m) (old ht m) (freshV b U m j))).conj hp)).congr
  intro a
  exact ⟨fun ⟨z,he,hz⟩ => (funext he).symm ▸ hz, fun hz => ⟨_,fun _ => rfl,hz⟩⟩

def endpoints (lo hi : Fin n → Option (Fin m)) (H : ℝ) (z : Space m) : Space (n+n) :=
  Fin.append (endpoint lo hi false H z) (endpoint lo hi true H z)

theorem endpoints_curve (lo hi : Fin n → Option (Fin m)) {f : (I → ℝ) → ℝ → Space m}
    (hf : Curve b f) :
    Curve b (fun (d : Option I → ℝ) t => endpoints lo hi (d none) (f (d ∘ some) t)) := by
  intro j α U d t y hd ht hy
  apply plug_curve hf (fun i => hd (some i)) ht
    (fun a z => endpoints lo hi (d a none) z j = y a)
  refine Fin.addCases ?_ ?_ j
  · intro i
    simpa only [endpoints,Fin.append_left] using endpoint_graph lo hi false (old (hd none) m)
      (freshV b U m) (old hy m) i
  intro i
  simpa only [endpoints,Fin.append_right] using endpoint_graph lo hi true (old (hd none) m)
    (freshV b U m) (old hy m) i

end EAC.ResultI.Count.HP.Uniform.Ruled
end

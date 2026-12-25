import BLower
import IUPrintedBorelTensorGroupLowerStock

namespace Blocks
open Cardinal InvariantsUniversality.BorelTensors InvariantsUniversality.KunenBorel
open scoped Classical
variable {k : Type} [Field k] {lie : Bool} {T : Set (Term k × Term k)} {n : ℕ}

/-- Measurability of the basic operations in the countable signature. -/
def Regular (H : Algebra k) [MeasurableSpace H.V] : Prop :=
  StandardBorelSpace H.V ∧
  Measurable (fun p : H.V × H.V => p.1 + p.2) ∧
  Measurable (fun x : H.V => -x) ∧
  (∀ r : k, Measurable (fun x : H.V => r • x)) ∧
  Measurable (fun p : H.V × H.V => H.op p.1 p.2)

def BorelHost (lie : Bool) (T : Set (Term k × Term k)) (n : ℕ) (internal : Bool) : Prop :=
  ∃ H : Algebra k, ∃ _ : MeasurableSpace H.V, Regular H ∧ Width.Law lie H.op ∧
    (internal = true → Member lie T n ℵ₀ H.op) ∧
    ∀ G : Algebra k, #G.V ≤ continuum → Member lie T n ℵ₀ G.op → Embeds G H

theorem Borel_external (h : BorelHost lie T n true) : BorelHost lie T n false := by
  obtain ⟨H,d,r,l,_,a⟩ := h
  exact ⟨H,d,r,l,by simp,a⟩

theorem measurable_word {H : Algebra k} [MeasurableSpace H.V] (hr : Regular H)
    {X : Type} [MeasurableSpace X] (n : ℕ) (f : Fin (n+1) → X → H.V)
    (hm : ∀ i, Measurable (f i)) :
    Measurable (fun x => word H.op n (fun i => f i x)) := by
  induction n with
  | zero => exact hm 0
  | succ n ih =>
    have h := ih (fun i => f i.castSucc) (fun i => hm i.castSucc)
    exact hr.2.2.2.2.comp (h.prodMk (hm (Fin.last _)))

theorem Borel_kunen [Countable k] (hn : 1 ≤ n) (he : Exact lie T n)
    (hb : BorelHost lie T n false) : Kunen ℝ := by
  obtain ⟨H,d,hr,_,_,h⟩ := hb
  let _ := d
  let _ := hr.1
  intro S
  let i₀ : Fin (n+1) := 0
  let i₁ : Fin (n+1) := ⟨1, Nat.succ_lt_succ hn⟩
  have ne : i₁ ≠ i₀ := fun e => Nat.one_ne_zero (congrArg Fin.val e)
  let D := fun t : Fin (n+1) → ℝ => decide ((t i₀,t i₁) ∈ S)
  obtain ⟨G,hg,hm,hc⟩ := legal_codes he (one_lt_aleph0.le) aleph0_le_continuum
    ((mk_le_aleph0_iff.mpr inferInstance).trans aleph0_le_continuum) mk_real.le D
  obtain ⟨g,hg'⟩ := codes_transport hc (h G hg hm)
  let P := fun i : Fin (n+1) => fun p : H.V × H.V =>
    if i = i₀ then p.1 else if i = i₁ then p.2 else g (i,0)
  have hp (i : Fin (n+1)) : Measurable (P i) := by
    by_cases a : i = i₀
    · simpa [P,a] using (measurable_fst : Measurable (fun p : H.V × H.V => p.1))
    · by_cases b : i = i₁
      · simpa [P,b,ne] using (measurable_snd : Measurable (fun p : H.V × H.V => p.2))
      · simp [P,a,b]
  let R := {p : H.V × H.V | word H.op n (fun i => P i p) ≠ 0}
  have mr : MeasurableSet R := ((measurable_word hr n P hp) (measurableSet_singleton 0)).compl
  have eq : S = {z : ℝ × ℝ | (g (i₀,z.1), g (i₁,z.2)) ∈ R} := by
    ext z
    let v := fun i : Fin (n+1) => if i = i₀ then z.1 else if i = i₁ then z.2 else 0
    have hv : (fun i => P i (g (i₀,z.1), g (i₁,z.2))) = fun i => g (i, v i) := by
      funext i
      by_cases a : i = i₀
      · simp [P,v,a]
      · by_cases b : i = i₁
        · simp [P,v,b,ne]
        · simp [P,v,a,b]
    change z ∈ S ↔ word H.op n (fun i => P i (g (i₀,z.1), g (i₁,z.2))) ≠ 0
    rw [hv, hg' v]
    simp [D,v,ne]
  rw [eq]
  exact bRectPullback mr (fun x => g (i₀,x)) (fun y => g (i₁,y))

end Blocks

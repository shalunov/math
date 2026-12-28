/-
Genuine finite lists, including lists of partial programs. A successful
selector returns a program for the *unjumped* oracle.
-/
import IU42UniformChoice

set_option autoImplicit false
noncomputable section
namespace IUA42

theorem realize {α : Type} [Primcodable α] {y : Tape} {u : ℕ} {R : α → ℕ → Prop}
    (h : ∀ t : α, ∃ p, phi y u (Encodable.encode t) = Part.some p ∧ R t p) :
    ∃ f : α → ℕ, ComputableIn (bits y) f ∧ ∀ t, R t (f t) := by
  choose f hf hc using h
  have hp : Primrec (fun t : α => (u,Encodable.encode t)) :=
    (Primrec.const u).pair Primrec.encode
  have hv := (phi_rec y).comp hp.computableIn
  exact ⟨f,hv.of_eq (g := fun t => Part.some (f t)) hf,hc⟩

/-- Finite choice for a fixed reduction of x to y, uniform in the
height and in the list. No promise concerning the other entries is used. -/
theorem finite_choice {x y : Tape} (hx : Red x y) :
    ∃ f : ℕ × List ℕ → ℕ, ComputableIn (bits (J y)) f ∧
      ∀ n L, (∃ p ∈ L, Correct x y n p) → Correct x y n (f (n,L)) := by
  obtain ⟨e,he⟩ := (red_iff x y).mp hx
  obtain ⟨u,hu⟩ := fixed_index_choice e
  have h : ∀ t : ℕ × List ℕ, ∃ p,
      phi (J y) u (Encodable.encode t) = Part.some p ∧
        ((∃ q ∈ t.2, Correct x y t.1 q) → Correct x y t.1 p) := by
    rintro ⟨n,L⟩
    exact hu x y he n L
  obtain ⟨f,hf,hc⟩ := realize (R := fun t : ℕ × List ℕ => fun p =>
    (∃ q ∈ t.2, Correct x y t.1 q) → Correct x y t.1 p) h
  exact ⟨f,hf,fun n L => hc (n,L)⟩

def Trace (x y : Tape) : Prop :=
  ∃ s : ℕ → ℕ, ComputableIn (bits (J y)) s ∧
    ∀ n j k, j ≤ n → phi y (s n) (Nat.pair j k) = Part.some (iter j x k).toNat

theorem trace_of_bound {x y : Tape} (hx : Red x y) {u : ℕ → ℕ} (hu : ComputableIn (bits y) u)
    (h : ∀ n, ∃ p ≤ u n, Correct x y n p) : Trace x y := by
  obtain ⟨f,hf,hc⟩ := finite_choice hx
  have hlist := (Primrec.list_range.comp Primrec.succ).computableIn.comp (lower (le_J y) hu)
  refine ⟨_,hf.comp (Primrec.id.computableIn.pair hlist),?_⟩
  intro n j k hj
  obtain ⟨p,hp,hr⟩ := h n
  have hs := hc n (List.range (u n + 1)) ⟨p,List.mem_range.mpr (Nat.lt_succ_of_le hp),hr⟩ j hj k
  rw [slot_succ] at hs
  exact Part.eq_some_iff.mpr hs

theorem Trace.reduces {x y : Tape} (h : Trace x y) : Red (A x) (J y) := by
  obtain ⟨s,hs,hr⟩ := h
  have ht := (hs.comp (Primrec.fst.comp .unpair).computableIn).pair Primrec.id.computableIn
  have hy : RecursiveIn (bits (J y)) fun z : ℕ × ℕ => phi y z.1 z.2 :=
    Nat.RecursiveIn.subst (phi_rec y)
      (fun g hg => by rw [Set.mem_singleton_iff.mp hg]; exact RecursiveIn.iff_nat.mp (le_J y))
  have hv := hy.comp ht
  refine ofRead (hv.of_eq ?_)
  intro i
  have he := hr i.unpair.1 i.unpair.1 i.unpair.2 le_rfl
  rw [Nat.pair_unpair] at he
  exact he

end IUA42

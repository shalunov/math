import ExtensionAmbient1636

/-! An internal positive finite arity need not admit even an injection
of its positions into the Fin (n + 1) of an ambient cycle signature. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name EastonGround IU1632 Steps
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)

theorem numeral_in {m n : ℕ} (h : m < n) {p : A} : p ≤ mem (vn m) (vn n) :=
  member (revN (finite_name m)) (member' (revN (finite_name n)) (ord_in (Nat.cast_lt.mpr h)))

theorem numeral_compare (n : ℕ) {d : Obj U} (hd : d ∈ omega U) :
    d ∈ numeral U n ∨ d = numeral U n ∨ numeral U n ∈ d := by
  obtain ⟨x,rfl⟩ := onto U d
  rw [omega,mem_obj,list_mem] at hd
  rw [numeral,mem_obj,eq_obj,mem_obj,← either,← either]
  refine U.up (iSup_le fun i => ?_) hd
  rcases lt_trichotomy i n with h|rfl|h
  · exact (member (revN le_rfl) (numeral_in h)).trans le_sup_left
  · exact le_sup_left.trans le_sup_right
  · exact (member' (revN le_rfl) (numeral_in h)).trans (le_sup_right.trans le_sup_right)

theorem below_numeral (n : ℕ) {x : Obj U} (h : x ∈ numeral U n) : ∃ m, x = numeral U m := by
  induction n with
  | zero => exact (not_null U x h).elim
  | succ n ih =>
    change x ∈ obj U (insertTop (vn n) (vn n)) at h
    rw [← adj_at,mem_adj] at h
    exact h.elim (fun e => ⟨n,e⟩) ih

theorem numeral_injective : Function.Injective (numeral U) := by
  intro m n h
  by_contra hn
  exact U.bot (U.up (finite_list.apart m n hn).le ((eq_obj U).mp h))

theorem unbounded_arity {P : Type} [Preorder P] (F : Table P) (e : Roster)
    (V : Ultra (PosetRO (Pair F e))) :
    ∃ d ∈ omega V, ∃ a ∈ omega V, a = adj d d ∧
      (∀ n, numeral V n ∈ d) ∧
      ∀ n : ℕ, ¬ Nonempty ({x // x ∈ a} ↪ Fin (n + 1)) := by
  obtain ⟨w,hw⟩ := Integral.nonstandard F e V
  obtain ⟨d,hd,h⟩ := missing_numeral V w (fun n => by
    rw [← IU1645.Test.atom_at];exact hw n)
  have all (n) : numeral V n ∈ d := by
    rcases numeral_compare V n hd with q|q|q
    · obtain ⟨m,hm⟩ := below_numeral V n q
      exact (h m hm).elim
    · exact (h n q).elim
    · exact q
  refine ⟨d,hd,_,(infinity V).2 d hd,rfl,all,fun n he => ?_⟩
  obtain ⟨g⟩ := he
  let f (k : ℕ) : {x // x ∈ adj d d} := ⟨numeral V k,(mem_adj V ..).mpr (.inr (all k))⟩
  have hf : Function.Injective f := fun _ _ e => numeral_injective V (congrArg Subtype.val e)
  let _ := Finite.of_injective (fun k => g (f k)) (g.injective.comp hf)
  exact not_finite ℕ
end IU.Model1636.Extension

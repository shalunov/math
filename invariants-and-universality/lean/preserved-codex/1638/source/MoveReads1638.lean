import Transport1638
import Permutation1638
import Supports1638
import Trace1638

/-! §16.3.8, lines 3480–3487. After deciding one host, carry the
condition and both complete families of witnessing labels into its
reserved set. The host and requested bits stay fixed throughout. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1638
open Cardinal Set IU1632 IU1637Cohen EastonGround IU.Root.Packing
universe u
variable {I K : Type u} {b θ : Cardinal.{u}}
    {S L : Set (Word ℵ₀ θ)} {p : Cohen ℵ₀ θ}

/-- One set of at most μ words suffices for every possible value of
every label of the map. -/
theorem map_support {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hi : #I ≤ μ)
    (f : I → Index (RO θ) K) :
    ∃ T : Set (Word ℵ₀ θ), #T ≤ μ ∧ ∀ i k, Supported (coords T) ((f i).piece k) :=
  support_of_cc le_rfl (cohenCC θ) hμ hi (fun i => (f i).piece)
    ⟨fun i => (f i).total, fun i _ _ h => (f i).apart h⟩

/-- The same permutation carries both comparisons of the same tuple.
Both signs of each supported Boolean value are fixed. -/
theorem move_trace (e : Equiv.Perm (Word ℵ₀ θ)) (he : ∀ i ∈ S, e i = i)
    {H : Slot b → Slot b → RO θ} {d : RO θ} {f g : Index (RO θ) (Slot b)}
    (hH : ∀ i k, Supported (coords S) (H i k))
    (hd : Supported (coords S) d) (h : Trace (condition p) H f g d) :
    Trace (condition (move e p)) H (shift (moveRO e) f) (shift (moveRO e) g) d := by
  intro i k
  have hp := (moveRO e).monotone (h i k).1
  have hn := (moveRO e).monotone (h i k).2
  rw [OrderIso.map_inf, OrderIso.map_inf, OrderIso.map_inf, moveRO_condition,
    moveRO_fix e he hd, moveRO_fix e he (hH i k)] at hp
  rw [OrderIso.map_inf, OrderIso.map_inf, OrderIso.map_inf, moveRO_condition,
    moveRO_fix e he (hd.compl le_rfl), moveRO_fix e he ((hH i k).compl le_rfl)] at hn
  exact ⟨hp, hn⟩

/-- The condition and both witnessing families share a single permutation.
The reservation depends only on the host and the distinguished columns. -/
theorem packTrace {H : Slot b → Slot b → RO θ} {A : I → K → RO θ}
    {f : I → Index (RO θ) (Slot b)} {g : K → Index (RO θ) (Slot b)}
    (hb : ℵ₀ ≤ b) (hI : #I ≤ b) (hK : #K ≤ b)
    (hL : ∀ T : Set (Word ℵ₀ θ), #T ≤ b →
      ∃ e : Equiv.Perm (Word ℵ₀ θ), (∀ i ∈ S, e i = i) ∧ MapsTo e T L)
    (hH : ∀ i k, Supported (coords S) (H i k))
    (hA : ∀ x y, Supported (coords S) (A x y))
    (h : ∀ x y, Trace (condition p) H (f x) (g y) (A x y)) :
    ∃ (q : Retained ℵ₀ (coords L)) (u : I → Index (RO θ) (Slot b))
      (v : K → Index (RO θ) (Slot b)),
      (∀ x i, Supported (coords L) ((u x).piece i)) ∧
      (∀ y k, Supported (coords L) ((v y).piece k)) ∧
      ∀ x y, Trace (condition q.val) H (u x) (v y) (A x y) := by
  obtain ⟨T, hT, ht⟩ := map_support hb hI f
  obtain ⟨U, hU, hu⟩ := map_support hb hK g
  let V := (T ∪ U) ∪ (Prod.fst '' dom p)
  have hv : #V ≤ b := (mk_union_le _ _).trans (add_le_of_le hb
    ((mk_union_le _ _).trans (add_le_of_le hb hT hU))
    (mk_image_le.trans (p.small.le.trans hb)))
  obtain ⟨e, he, hm⟩ := hL V hv
  have hr : Retains (coords V) p := fun x hx => Or.inr ⟨x, hx, rfl⟩
  have hmt : MapsTo e T L := fun _ hx => hm (Or.inl (Or.inl hx))
  have hmu : MapsTo e U L := fun _ hx => hm (Or.inl (Or.inr hx))
  exact ⟨⟨move e p, move_retains e hm hr⟩, fun x => shift (moveRO e) (f x),
    fun y => shift (moveRO e) (g y),
    fun x i => moveRO_support e hmt (ht x i), fun y k => moveRO_support e hmu (hu y k),
    fun x y => move_trace e he hH (hA x y) (h x y)⟩

end IU1638
end
#print axioms IU1638.map_support
#print axioms IU1638.move_trace
#print axioms IU1638.packTrace

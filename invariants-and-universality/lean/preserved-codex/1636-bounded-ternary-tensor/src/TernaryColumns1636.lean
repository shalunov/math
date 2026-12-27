import TernaryOutput1636
import TernaryEmbedding1636

/-! Finite cylinder columns are independent with both ternary signs.
We reuse the separation of finitely many reals from the public charts. -/
noncomputable section
namespace IU.Model1636.Hosts.Ternary
open Steps IU1633 IU1645
open Binary (holds cell isolate)
variable {A : Type} [CompleteBooleanAlgebra A] {p q : A}
  {r : V → RealName A} (hr : Bijection r)

def column (r : V → RealName A) (i : V) : Y A :=
  fun n => cutD (holds (r i) (cell n)) (Test.atom 1) 0
def columns (r : V → RealName A) := Finsupp.linearCombination K (column r)
theorem column_at (i : V) : columns r (basis i) = column r i := by
  rw [columns,basis,Finsupp.linearCombination_single,one_smul]

theorem vanishes (u : W V) (n : ℕ)
    (h : ∀ j ∈ u.support, q ≤ (holds (r j) (cell n))ᶜ) : q ≤ (columns r u n).piece 0 := by
  induction u using span_ind with
  | zero => rw [map_zero]; exact selfD _ 0
  | step i k v hi hk ih =>
    rw [supp hi hk] at h
    have hv := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have he : q ≤ (column r i n).piece 0 := (h i (Finset.mem_insert_self ..)).trans
      (atD (offD _ _ _) (selfD _ 0))
    rw [map_add,Pi.add_apply]
    rcases (casesK k).resolve_left hk with rfl|rfl
    · rw [show Finsupp.single i (1:K) = basis i from rfl,column_at]
      simpa only [zero_add] using addD he hv
    rw [single_two,map_add,column_at,Pi.add_apply]
    simpa only [zero_add] using addD (addD he he) hv

def colors : W V →ₗ[K] Section (output hr) := (liftY hr).comp (columns r)
theorem independent_colors : Section.Independent (colors hr) := by
  intro q hn u
  induction u using span_ind with
  | zero => exact fun _ => rfl
  | step i k v hi hk _ =>
    intro he
    obtain ⟨b,hb,bq,t,ht,hs⟩ := isolate hr hi hn
    obtain ⟨n,rfl⟩ := (show Function.Surjective cell from (exists_surjective_nat Binary.Cell).choose_spec) t
    have hz : b ≤ (columns r (Finsupp.single i k + v) n).piece 0 :=
      atD (mask_iff.mp ((write_eq hr _ _ _).mp (bq.trans he)) n) (selfD _ 0)
    have hv := vanishes v n hs
    have hc : b ≤ (column r i n).piece 1 := ht.trans (atD (onD _ _ _) (selfD _ 1))
    have hnz : b ≤ (columns r (Finsupp.single i k + v) n).piece k := by
      rw [map_add,Pi.add_apply]
      rcases (casesK k).resolve_left hk with rfl|rfl
      · rw [show Finsupp.single i (1:K) = basis i from rfl,column_at]
        simpa only [add_zero] using addD hc hv
      rw [single_two,map_add,column_at,Pi.add_apply]
      simpa only [add_zero] using addD (addD hc hc) hv
    exact (hb.not_ge ((le_inf hnz hz).trans ((columns r _ n).apart hk).le_bot)).elim

end IU.Model1636.Hosts.Ternary

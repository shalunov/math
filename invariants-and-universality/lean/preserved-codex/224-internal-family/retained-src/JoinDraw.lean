import TapeSup
import RawSplit
import Normalize

open InvariantsUniversality.LeastSupports.GoodPrefix
open Equiv
namespace RMatching.Converse
noncomputable section

variable {I J : Type*} {U : Set I} {K : Set J}

def draw (a r : I → Tape) (i : I) := degree (interleave (a i) (r i))

def raw (G : Subgroup (Perm I)) (a r : I → Tape) := orb G (draw a r)

variable (a : I → Tape) (b : J → Tape) (δ : U → K) (sur : Function.Surjective δ)
  (fin : ∀ j : K, {i : U | δ i = j}.Finite)
  (ha : ∀ i : U, Nat.RecursiveIn {bits (b (δ i))} (bits (a i)))

include ha in
theorem marked_join (c : Coding δ) (r : I → Tape) (j : K) :
    degree (b j) ⊔ (fin j).toFinset.sup' ((fin j).toFinset_nonempty.mpr (sur j))
      (fun i => draw a r i.val) = degree (interleave (b j) (mux c r j)) := by
  apply eq_of_forall_ge_iff
  intro d
  simp only [draw, mux, sup_le_iff, Finset.sup'_le_iff, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq, inter_le, pack_le]
  constructor
  · exact fun h => ⟨h.1, fun k => (h.2 _ (c.order j k).property).2⟩
  · rintro ⟨hb, hr⟩
    refine ⟨hb, fun i hi => ⟨?_, ?_⟩⟩
    · have e := (degree_le _ _).mpr (ha i)
      rw [hi] at e
      exact e.trans hb
    · obtain ⟨k, hk⟩ := (c.order j).surjective ⟨i, hi⟩
      simpa only [hk] using hr k

variable {G : Subgroup (Perm I)} {H : Subgroup (Perm J)}
  (hb : ∀ h : H, ∀ j, degree (b (h.val j)) = degree (b j))
  (inv : ∀ g : G, ∀ i ∈ U, g.val i ∈ U)
  (eqv : ∀ g : G, ∃ h : fixAt H Kᶜ, ∀ i : U,
    (δ ⟨g.val i.val, inv g i.val i.property⟩).val = h.val (δ i).val)

include ha in
theorem inserted (c : Coding δ) (r : I → Tape) (v : ↥(Kᶜ : Set J) → Tape) :
    insertOrbit (degree ∘ b) δ sur fin hb inv eqv (raw G a r)
      (raw (induced H K) ((Kᶜ : Set J).domRestrict b) v) =
      raw H b (glue K (mux c r) v) := by
  change orb H (assemble (degree ∘ b) δ sur fin (draw a r)
    (draw ((Kᶜ : Set J).domRestrict b) v)) = orb H _
  apply congrArg (orb H)
  funext j
  by_cases hj : j ∈ K
  · simp only [assemble, dite_eq_left hj, draw, glue_in K _ _ hj]
    exact marked_join a b δ sur fin ha c r ⟨j, hj⟩
  · simp only [assemble, dite_eq_right hj, draw, glue_out K _ _ hj]
    rfl

end
end RMatching.Converse

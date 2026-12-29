import PFJ.Branch

/-!
# Reading a full edge and repairing finitely many observations

The decoder only has to be continuous on inputs with pairwise distinct
addresses. The high base covers one relative code for that partial domain,
and countably many codes for finite changes of the padded stream.
-/

noncomputable section

open Set Filter Function
open scoped Classical
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.DegreeObstructions
open IUA41 PFJ.Cyclic

namespace PFJ.Tree

variable {k m : ℕ}

/-- Every threshold-sized or larger face computes the coded oracle. The cone
of bases is independent of the oracle, edge labels and branch addresses. -/
theorem coding (S : Finset (Fin m)) (hk : k ≤ S.card) :
    ∀ᶠ a in high, ∀ β : Cantor, ∀ w : Labels k β, ∀ z : Fin m → Cantor,
      Injective z → actualDegree β ≼ face a (S.image (branch (raw w) ∘ z)) := by
  have hc : k ≤ Fintype.card S := by simpa using hk
  let g (x : S → Cantor) := Geo.decode (addresses x, merge k x)
  let U := {x : S → Cantor | Injective (addresses x)}
  have hq : Continuous (fun x : S → Cantor => (addresses x, merge k x)) :=
    addresses_cont.prodMk merge_cont
  have hg : ContinuousOn g U :=
    (Geo.decode_continuousOn hc).comp hq.continuousOn (fun _ hx => hx)
  filter_upwards [high_many g U hg] with a ha
  intro β w z hz
  let x := branch (raw w) ∘ sel S z
  have hi : Injective (sel S z) := fun _ _ he => Subtype.ext (hz he)
  have hx : x ∈ U := by
    change Injective (addresses (branch (raw w) ∘ sel S z))
    rw [addresses_branch]
    exact hi
  have hd : g x = β := by
    change Geo.decode (addresses (branch (raw w) ∘ sel S z),
      merge k (branch (raw w) ∘ sel S z)) = β
    rw [addresses_branch, merge_branch]
    apply Geo.decode_legal hi hc β w
    intro e i he
    rw [ite_eq_left he]
    rfl
  have h := ha _ (le_face a (S.image (branch (raw w) ∘ z))) x hx
    (fun i => selected_le (x := branch (raw w) ∘ z) a i)
  rw [hd] at h
  exact h

private def replacePrefix (k n : ℕ) (p : Fin n → Fin k → G) (x : Cantor) :=
  wrap (fun e => if h : e < n then p ⟨e,h⟩ else unwrap k x e)

private theorem replacePrefix_cont (k n : ℕ) (p : Fin n → Fin k → G) :
    Continuous (replacePrefix k n p) := by
  refine wrap_cont.comp (f := fun x e => if h : e < n then p ⟨e,h⟩ else unwrap k x e)
    (continuous_pi fun e => ?_)
  by_cases he : e < n
  · simp only [dite_eq_left he]
    exact continuous_const
  · simp only [dite_eq_right he]
    exact (continuous_apply e).comp unwrap_cont

/-- Finite prefix repairs are uniform in the two grids. -/
theorem finite_repairs (k : ℕ) :
    ∀ᶠ a in high, ∀ d, a ≼ d → ∀ u v : Grid k, u =ᶠ[atTop] v →
      actualDegree (wrap v) ≼ d → actualDegree (wrap u) ≼ d := by
  have ho : ∀ᶠ a in high, ∀ n, ∀ p : Fin n → Fin k → G, ∀ d, a ≼ d →
      ∀ x ∈ (univ : Set Cantor), actualDegree x ≼ d →
        actualDegree (replacePrefix k n p x) ≼ d :=
    eventually_countable_forall.mpr fun n => eventually_countable_forall.mpr fun p =>
      high_code _ _ (replacePrefix_cont k n p).continuousOn
  filter_upwards [ho] with a ha
  intro d hd u v huv hv
  obtain ⟨n,hn⟩ := eventually_atTop.mp huv
  let p : Fin n → Fin k → G := fun j => u j
  have he : replacePrefix k n p (wrap v) = wrap u := by
    unfold replacePrefix
    rw [unwrap_wrap]
    apply congrArg wrap
    funext e
    by_cases h : e < n
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
      exact (hn e (Nat.le_of_not_gt h)).symm
  rw [← he]
  exact ha n p d hd (wrap v) (mem_univ _) hv

private theorem uncurry_precomp {A B C D : Type}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    {f : B → C → D} {g : A → B} (hf : Continuous (uncurry f)) (hg : Continuous g) :
    Continuous (uncurry (fun a c => f (g a) c)) := by
  have h := hf.comp (f := fun t : A × C => (g t.1,t.2))
    ((hg.comp continuous_fst).prodMk continuous_snd)
  exact h

/-- A branch is computed from its own address and the wrapped label field. -/
theorem high_read (k : ℕ) :
    ∀ᶠ a in high, ∀ d, a ≼ d → ∀ (v : Grid k) (z : Cantor),
      actualDegree (wrap v) ≼ d → actualDegree z ≼ d → actualDegree (branch v z) ≼ d := by
  let f (x y : Cantor) := branch (unwrap k x) y
  have hf := uncurry_precomp (branch_cont (k := k)) (unwrap_cont (k := k))
  filter_upwards [high_two f hf] with a ha
  intro d hd v z hv hz
  simpa only [f, unwrap_wrap] using ha d hd (wrap v) z hv hz

end PFJ.Tree


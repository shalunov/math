import CommonLower224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
variable {E o y F : M.obj}
variable {i j k : M.obj} {x : Real M}

theorem frozen_common (m : FairFacts M) (b j : M.obj) (y : Real M) :
    Typical M (single M j) (fun r => ∀ x : Real M, TLe x y → TLe x (X M b r j) →
      Common M b j x) := by
  let P := fun n t => ∀ x : Real M, Evaluated y x (asN M n) →
    TLe x (X M b t j) → Common M b j x
  have d : D (base M).up (fun t => P t.1 t.2) := by
    unfold P Common single X IU222FO.row
    cone224
  have w (n) (_ : M.mem n M.omega) : Typical M (single M j) (P n) := by
    by_cases h : ∃ x, Evaluated y x (asN M n)
    · obtain ⟨x,hx⟩ := h
      exact (forces m.zero_one b j x).imp fun _ _ u z hz => (indexed_unique hx hz) ▸ u
    exact typical_all fun _ _ x e => (h ⟨x,e⟩).elim
  apply (m.simultaneous (finite_countable (single_fin _ _)) (countable_omega M) P d w).imp
  intro r _ h x le
  obtain ⟨n,v⟩ := (indexed_iff _ _).mpr le
  exact h _ n.ok x (by rwa [asN_v])

theorem pair_law (m : FairFacts M) (cj : CountableIn M J) (b : M.obj)
    (hj : M.mem j J) (hk : M.mem k J) (ne : j ≠ k) :
    Typical M J (fun r => degree (X M b r j) ≠ degree (X M b r k) ∧
      ∀ x : Real M, TLe x (X M b r k) → TLe x (X M b r j) → Common M b j x) := by
  let D₀ := erase M J j
  have u : IU222FO.Complement M J (single M j) D₀ := diff_spec _ _ _
  apply (section_iff m.sections cj (retained u) (omitted hj u)
    (P:=fun r => degree (X M b r j) ≠ degree (X M b r k) ∧
      ∀ x : Real M, TLe x (X M b r k) → TLe x (X M b r j) → Common M b j x)
    (by unfold Common single X IU222FO.row; cone224)).mpr
  apply typical_all
  intro r _
  apply (typical_pair (lower_null (single_mem.mpr (rfl : j=j)) b (X M b r k))
    (frozen_common m b j (X M b r k))).imp
  intro t _ h
  have a : ¬M.mem j D₀ := fun p => ((erase_spec _ _ _ _).mp p).2 rfl
  have c : M.mem k D₀ := (erase_spec _ _ _ _).mpr ⟨hk,Ne.symm ne⟩
  have y : X M b (splice M J D₀ r t) j = X M b t j := by
    rw [X,splice_at hj,ite_eq_right a]; rfl
  have z : X M b (splice M J D₀ r t) k = X M b r k := by
    rw [X,splice_at hk,ite_eq_left c]; rfl
  rw [y,z]
  exact ⟨fun e => h.1 ((degree_eq _ _).mp e).1,h.2⟩

theorem fixed_law (m : FairFacts M) (cj : CountableIn M J) (b : M.obj)
    (hj : M.mem j J) (x : Real M) :
    Typical M J (fun r => TLe x (X M b r j) → Common M b j x) := by
  have u : IU222FO.Complement M J (single M j) (erase M J j) := diff_spec _ _ _
  apply (section_iff m.sections cj (retained u) (omitted hj u)
    (P:=fun r => TLe x (X M b r j) → Common M b j x)
    (by unfold Common single X IU222FO.row; cone224)).mpr
  apply typical_all
  intro r _
  apply (forces m.zero_one b j x).imp
  intro t _ h
  rw [X,splice_at hj,ite_eq_right (show ¬ M.mem j (erase M J j) from fun p =>
    ((erase_spec _ _ _ _).mp p).2 rfl)]
  exact h

end Joined224

import B2FirstLarge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}

theorem choice_prefix_bound (m : V.Map I V.omega V.omega) (v : V.mem i V.omega) :
    ∃ e, V.mem e V.omega ∧ ∀ k, k = i ∨ V.mem k i → V.mem (V.app I k) e := by
  have h : ∀ n, V.mem n V.omega → ∃ j, V.mem j V.omega ∧
      ∀ k, V.mem k n → ∀ a, V.atPair I k a → V.mem a j := by
    refine V.induct (push V.omega (V.env I))
      (fun s => ∃ j, V.mem j (s 1) ∧ ∀ k, V.mem k (s 0) → ∀ a, V.atPair (s 2) k a →
        V.mem a j) (by sets16410) ?_ ?_
    · exact ⟨_,V.laws.infinity.1.1,fun k b => (V.laws.empty_spec k b).elim⟩
    rintro n w ⟨j,l,a⟩
    have r := (m.2 _ w).1
    have u : ∃ z, V.mem z V.omega ∧ V.sub j z ∧ V.mem (V.app I n) z := by
      rcases V.omega_ord.2.2 _ _ l r with t|t|t
      · subst j
        exact ⟨_,V.laws.infinity.1.2 _ r,fun _ k => (V.mem_succ _ _).mpr (.inl k),
          (V.mem_succ _ _).mpr (.inr rfl)⟩
      · exact ⟨_,V.laws.infinity.1.2 _ r,
          fun _ k => (V.mem_succ _ _).mpr (.inl (V.omega_ord.2.1 _ r _ t _ k)),
          (V.mem_succ _ _).mpr (.inr rfl)⟩
      exact ⟨_,l,fun _ k => k,t⟩
    obtain ⟨z,b,c,d⟩ := u
    refine ⟨z,b,?_⟩
    intro k e x f
    rcases (V.mem_succ _ _).mp e with p|rfl
    · exact c _ (a _ p _ f)
    exact (map_at m f) ▸ d
  obtain ⟨e,l,a⟩ := h _ (V.laws.infinity.1.2 _ v)
  refine ⟨e,l,?_⟩
  intro k b
  have p := (V.mem_succ _ _).mpr b.symm
  exact a _ p _ (m.2 _ (V.omega_ord.1 _ (V.laws.infinity.1.2 _ v) _ p)).2

theorem indices_injective (κ : V.obj → V.obj)
    (h : ∀ i j, V.mem j V.omega → V.mem i j → V.mem (κ (V.app I i)) (κ (V.app I j))) :
    V.InjOn I V.omega := by
  have neq : ∀ i j, V.mem j V.omega → V.mem i j → V.app I i ≠ V.app I j := by
    intro i j l p e
    have v := h i j l p
    rw [e] at v
    let x := κ (V.app I j)
    have b : V.mem x (V.pair x x) := (V.laws.pair_spec _ _ _).mpr (.inl rfl)
    obtain ⟨u,k,a⟩ := V.laws.foundation _ (nonempty_set b)
    have eq : u = x := ((V.laws.pair_spec _ _ _).mp k).elim id id
    subst u
    exact a _ v b
  intro i j k l e
  rcases V.omega_ord.2.2 _ _ k l with a|a|a
  · exact a
  · exact (neq i j l a e).elim
  exact (neq j i k a e.symm).elim


end IU13B2.Dyadic.InternalTree.Loom

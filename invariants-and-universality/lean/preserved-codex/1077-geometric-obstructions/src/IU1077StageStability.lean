import IU1077Morse
import IU1077SecondKind
set_option autoImplicit false
open scoped Classical
namespace IU1077.Graded.Parameters
noncomputable section
open Presentation Graded Function Set Subgroup
variable (P : Parameters)

theorem common {I : Type} [Finite I] (u v : I → F₂)
    (he : ∀ i, P.limitMap (u i) = P.limitMap (v i)) :
    ∃ m, ∀ k ≥ m, ∀ i, P.q k (u i) = P.q k (v i) := by
  choose r hr using fun i => (P.kernel_union _).mp (QuotientGroup.eq.mp (he i))
  obtain ⟨m,hm⟩ := Finite.exists_le r
  refine ⟨m,fun k hk i => QuotientGroup.eq.mpr ?_⟩
  exact normalClosure_mono (image_mono (P.ascending ((hm i).trans hk))) (hr i)

/-- Finite presentation of a finite limit is proved on the same two
generators. Realize its multiplication table AND both generator lifts
at a common finite stage, then descend back to the free group. -/
theorem stable [Finite P.GroupAtInfinity] :
    ∃ k, P.kernel (P.catalog k) = N P.relator := by
  have hsur : Surjective P.limitMap := QuotientGroup.mk'_surjective _
  choose l hl using hsur
  obtain ⟨m,hm⟩ := P.common
    (fun p : P.GroupAtInfinity × P.GroupAtInfinity => l (p.1*p.2))
    (fun p => l p.1 * l p.2) (fun p => by rw [hl,map_mul,hl,hl])
  obtain ⟨j,hj⟩ := P.common (fun i => l (P.limitMap (FreeGroup.of i))) FreeGroup.of (fun _ => hl _)
  let k := max m j
  let g : P.GroupAtInfinity →* P.G k := MonoidHom.mk' (fun a => P.q k (l a)) (by
    intro a b
    rw [← map_mul]
    exact hm k (le_max_left _ _) (a,b))
  have he : g.comp P.limitMap = P.q k :=
    FreeGroup.ext_hom _ _ (hj k (le_max_right _ _))
  refine ⟨k,le_antisymm (P.into_limit k) ?_⟩
  intro x hx
  have hh : P.limitMap x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
  apply (QuotientGroup.eq_one_iff _).mp
  change P.q k x = 1
  rw [← he,MonoidHom.comp_apply,hh,map_one]

theorem finite_breakdown (h : Finite P.GroupAtInfinity ∨ Finite P.Label) :
    ∃ k, P.kernel (P.catalog k) = N P.relator := by
  rcases h with h|h
  · exact P.stable
  obtain ⟨k,hk⟩ := bounded_relators P.relator P.rank
  exact ⟨k,(P.stage_closure k).trans hk⟩

/-- A simultaneous explicit obstruction to finiteness of the group
or the defining family. The missing geometric implication from a
trivial power to a cyclic periodic segment is not asserted here. -/
theorem periodic_obstruction (h : Finite P.GroupAtInfinity ∨ Finite P.Label) :
    ∃ k, (value (P.q k) (tape (20*k+1)))^P.p.val = 1 ∧
      ∀ m, 0 < m → m ≤ k → ¬ cyclicTwenty (tape (20*k+1)) m := by
  obtain ⟨k,hk⟩ := P.finite_breakdown h
  refine ⟨k,?_,fun m hm hmk => no_cyclic_twenty hm (by omega)⟩
  rw [value,← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  rw [hk]
  apply (QuotientGroup.eq_one_iff _).mp
  change P.limitMap (_ ^ _) = 1
  rw [map_pow,exponent]

theorem nonempty_high_rank [Infinite P.Label] (n : ℕ) :
    ∃ k ≥ n, (periods (P.q k) (k+1)).Nonempty := by
  have hn : ¬ ∀ i : P.Label, P.rank i ≤ n := by
    intro h
    have hf := P.finite_labels n
    rw [show {i : P.Label | P.rank i ≤ n} = univ from eq_univ_of_forall h] at hf
    exact infinite_univ hf
  obtain ⟨i,hi⟩ := not_forall.mp hn
  obtain ⟨k,hk,he⟩ := P.occurs i
  exact ⟨k,by omega,i.val.1,he.1⟩

end
end IU1077.Graded.Parameters

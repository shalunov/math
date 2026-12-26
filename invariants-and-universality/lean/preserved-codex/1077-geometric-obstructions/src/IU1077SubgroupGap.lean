import IU1077StageStability
set_option autoImplicit false
open scoped Classical
namespace IU1077.Graded.Parameters
noncomputable section
open Presentation Graded Function Set Subgroup

variable (P : Parameters)

theorem power_recovers {a : P.GroupAtInfinity} {m : ℤ} (hne : a^m ≠ 1) :
    zpowers (a^m) = zpowers a := by
  have hn : a ≠ 1 := fun he => hne (by simp [he])
  have := (P.finite_order a).finite_zpowers
  apply Subgroup.eq_of_le_of_card_ge
  · exact zpowers_le.mpr ⟨m,rfl⟩
  rw [P.cyclic_size hn,P.cyclic_size hne]

def relocate (H : Subgroup P.GroupAtInfinity) (u : P.GroupAtInfinity) :=
  H.map (MulAut.conj u).toMonoidHom

theorem relocate_card (H : Subgroup P.GroupAtInfinity) (u : P.GroupAtInfinity) :
    Nat.card (P.relocate H u) = Nat.card H :=
  (Nat.card_congr (H.equivMapOfInjective (MulAut.conj u).toMonoidHom
    (MulAut.conj u).injective).toEquiv).symm

theorem relocate_proper {H : Subgroup P.GroupAtInfinity} (ht : H ≠ ⊤)
    (u : P.GroupAtInfinity) : P.relocate H u ≠ ⊤ := by
  intro h
  exact ht (Subgroup.map_injective (f := (MulAut.conj u).toMonoidHom)
    (MulAut.conj u).injective (h.trans (Subgroup.map_equiv_top (MulAut.conj u)).symm))

/-- Every nontrivial subgroup contains, after conjugation, a full
period subgroup and not merely a power of the period. -/
theorem normalize_subgroup (H : Subgroup P.GroupAtInfinity) (hb : H ≠ ⊥) :
    ∃ (u : P.GroupAtInfinity) (k : ℕ) (A : Word),
      A ∈ periods (P.q k) (k+1) ∧ value P.limitMap A ≠ 1 ∧
      value P.limitMap A ∈ P.relocate H u := by
  obtain ⟨⟨g,hg⟩,hne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hb
  have hn : g ≠ 1 := fun h => hne (Subtype.ext h)
  rcases P.represent g with h|⟨k,A,hA,u,m,hm⟩
  · exact (hn h).elim
  have h1 : (value P.limitMap A)^m ≠ 1 := fun he => hn (by rw [hm,he,mul_one,mul_inv_cancel])
  refine ⟨u⁻¹,k,A,hA,fun he => h1 (by simp [he]),?_⟩
  have h2 : (value P.limitMap A)^m ∈ P.relocate H u⁻¹ := by
    refine ⟨g,hg,?_⟩
    change u⁻¹*g*(u⁻¹)⁻¹ = _
    rw [hm]
    group
  have h3 := zpowers_le.mpr h2
  rw [P.power_recovers h1] at h3
  exact h3 (mem_zpowers _)

/-- A proper subgroup of unexpected size would contain a normalised
period with an element beyond the whole short-word ball, but none
of the words in that ball outside the cyclic subgroup. -/
theorem subgroup_gap (H : Subgroup P.GroupAtInfinity) (hb : H ≠ ⊥) (ht : H ≠ ⊤)
    (hs : Nat.card H ≠ P.p.val) :
    ∃ (u : P.GroupAtInfinity) (k : ℕ) (A : Word),
      A ∈ periods (P.q k) (k+1) ∧
      let a := value P.limitMap A
      let L := P.relocate H u
      a ≠ 1 ∧ a ∈ L ∧
      (∃ w : Word, value P.limitMap w ∈ L ∧ value P.limitMap w ∉ zpowers a) ∧
      (∀ w : Word, value P.limitMap w ∈ L → value P.limitMap w ∉ zpowers a →
        P.d*(k+1) < w.length) := by
  obtain ⟨u,k,A,hA,hn,ha⟩ := P.normalize_subgroup H hb
  refine ⟨u,k,A,hA,hn,ha,?_,?_⟩
  · by_contra! hh
    have he : P.relocate H u = zpowers (value P.limitMap A) := by
      refine le_antisymm ?_ (zpowers_le.mpr ha)
      intro g hg
      obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective (N P.relator) g
      have h := hh v.toWord
      rw [value,spell,FreeGroup.mk_toWord] at h
      exact h hg
    exact hs ((P.relocate_card H u).symm.trans
      ((congrArg (fun K : Subgroup P.GroupAtInfinity => Nat.card K) he).trans (P.cyclic_size hn)))
  intro w hw hne
  by_contra! hle
  exact P.relocate_proper ht u (P.short_generates hA ha (by rw [hA.1.1]; exact hle) hw hne)

end
end IU1077.Graded.Parameters

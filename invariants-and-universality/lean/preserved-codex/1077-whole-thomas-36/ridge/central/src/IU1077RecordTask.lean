import IU1077MarkedCoordinates
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

abbrev Inquiry := Seed × Seed × Seed × FreeCentre
def pairTest (M : Stage) (x y s : Seed) :=
  Commute (M.π y) (M.π x) ∨ ∃ u ∈ closure ({x,y} : Set Seed), M.π u = M.π s

theorem all_queries : ∃ f : ℕ → Inquiry, Surjective f := by
  have : Countable Seed := by have := seed_fg; exact countable_fg _
  let g (f : ℕ →₀ ℤ) := f.support.image fun n => (n,f n)
  have read (f : ℕ →₀ ℤ) (n : ℕ) (j : ℤ) :
      (n,j) ∈ g f ↔ f n ≠ 0 ∧ f n = j := by simp [g]
  have : Countable (ℕ →₀ ℤ) := Function.Injective.countable (f := g) (by
    intro f v e
    ext n
    have eq (j : ℤ) : (f n ≠ 0 ∧ f n = j) ↔ v n ≠ 0 ∧ v n = j := by rw [← read,← read,e]
    by_cases l : f n = 0
    · by_cases r : v n = 0
      · exact l.trans r.symm
      exact ((eq _).mpr ⟨r,rfl⟩).2
    exact ((eq _).mp ⟨l,rfl⟩).2.symm)
  have : Countable FreeCentre := Multiplicative.toAdd.injective.countable
  exact exists_surjective_nat _

variable (D : Ledger L)
include h in
theorem test_record (x y s : Seed) (R : ℕ) :
    ∃ M : Stage, ∃ C : Ledger M, D.K ≤ C.K ∧ Eligible M ∧ keeps L M (seedWords.ball R) ∧
      pairTest M x y s := by
  by_cases u : Commute (L.π y) (L.π x)
  · exact ⟨L,D,le_rfl,h,fun _ _ _ _ eq => eq,.inl u⟩
  let H := closure ({x,y} : Set Seed)
  obtain ⟨i,j⟩ := inf_image (H := H) x y (subset_closure (by simp)) (subset_closure (by simp)) u h
  obtain ⟨M,C,k,hm,r,b,hb,e⟩ := mixed_record h D i j s 1 R
  have z : M.π (b*s) = 1 := (QuotientGroup.eq_one_iff _).mpr
    ((C.domain _).mpr ⟨1,e⟩)
  rw [map_mul] at z
  exact ⟨M,C,k,hm,r,.inr ⟨b⁻¹,inv_mem hb,by rw [map_inv]; exact inv_eq_of_mul_eq_one_right z⟩⟩

def Handles (C : Ledger L) (q : Inquiry) :=
  (∃ y ∈ _root_.commutator Seed, (y,q.2.2.2) ∈ C.K) ∧
  IsOfFinOrder (L.π q.1) ∧ pairTest L q.1 q.2.1 q.2.2.1

include h in
theorem run_record (q : Inquiry) {S : Set Seed} (fin : S.Finite) :
    ∃ M : Stage, ∃ C : Ledger M, D.K ≤ C.K ∧ Eligible M ∧ keeps L M S ∧ Handles C q := by
  obtain ⟨R,_,le⟩ := seedWords.finite_request fin 0
  obtain ⟨M,T,k,g,kt,b,hb,u⟩ := tag_coordinate h D q.2.2.2 R
  obtain ⟨N,U,l,f,ku,o⟩ := power_record g T q.1 R
  obtain ⟨P,V,m,a,kv,ans⟩ := test_record f U q.1 q.2.1 q.2.2.1 R
  let p : N.Q →* P.Q := QuotientGroup.map _ _ (MonoidHom.id Seed) (base_mono U m)
  exact ⟨P,V,k.trans (l.trans m),a,fun x hx y hy e =>
    kt x (le hx) y (le hy) (ku x (le hx) y (le hy) (kv x (le hx) y (le hy) e)),
    ⟨b,hb,m (l u)⟩,p.isOfFinOrder o,ans⟩

end
end IU1077.Cap.Filling

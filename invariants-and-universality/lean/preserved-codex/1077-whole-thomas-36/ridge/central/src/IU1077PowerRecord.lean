import IU1077MixedRecord
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

open Spin
variable (D : Ledger L)
include h
/-- A large prime power filling can also retain every previously
prescribed central coordinate. -/
theorem power_record (u : Seed) (R : ℕ) :
    ∃ M : Stage, ∃ C : Ledger M, D.K ≤ C.K ∧ Eligible M ∧ keeps L M (seedWords.ball R) ∧
      IsOfFinOrder (M.π u) := by
  by_cases e : IsOfFinOrder (L.π u)
  · exact ⟨L,D,le_rfl,h,fun _ _ _ _ z => z,e⟩
  obtain ⟨v,_,a,g,_⟩ := power_radius h e
  obtain ⟨s,q⟩ := power_ready h e a
  obtain ⟨r,keep⟩ := protected_power h e a R
  obtain ⟨δ,hh⟩ := h.hyperbolic
  let W := metric L
  let w := L.π v
  obtain ⟨C,line⟩ := W.linear_axis hh (primitive_regular e a)
  let d := 2*(0+100*W.span w C δ)*W.width δ
  obtain ⟨p,b,hp⟩ := Nat.exists_infinite_primes (s+r+d+3)
  have depth : d < p := by omega
  let F : Rotation W w p :=
    ⟨spinning h e a hh line p 0 depth,rfl,local_spinning h e a hh line p 0 depth,
      fun f => primitive_regular e a (f.of_pow hp.ne_zero),by
        intro x eq
        have t : (1 : L.Q)⁻¹*x ∈ zpowers w := wheel_identifies h e a hp.ne_zero eq
        rwa [inv_one,one_mul] at t⟩
  let M := L.odd u v p
  have eq : M = L.add {L.π (v^p)} := by unfold M; rw [map_pow,Level.odd,Level.powerWords,ite_eq_right e]
  have ex : ∃ T : Ledger M, D.K ≤ T.K := by
    rw [eq]
    obtain ⟨T,k,_⟩ := extend_record D (v^p) 1 F (map_pow _ _ _)
    exact ⟨T,k⟩
  obtain ⟨T,k⟩ := ex
  exact ⟨M,T,k,(q p (by omega) hp (hp.odd_of_ne_two (by omega))).1,keep p (by omega),
    L.odd_torsion u v p hp.pos (fun _ => ⟨1,by decide,by rw [pow_one]; exact g⟩)⟩

end
end IU1077.Cap.Filling

import FaceConclusion1794

/-! No finite set can enumerate omega. Here finiteness can be witnessed by a finite family of representatives, with duplicates permitted. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

theorem tick_lt (n m : ℕ) (h : n < m) : tick.{u} n ∈ tick m :=
  (ordinal_member _ _).mpr ⟨_,by exact_mod_cast h,.refl _⟩

theorem tick_ne (n m : ℕ) (h : n < m) : ¬(tick.{u} n).Equiv (tick.{u} m) :=
  fun e => PSet.mem_wf.irrefl.irrefl _ ((PSet.Mem.congr_left e).mp (tick_lt _ _ h))

theorem omega_initial_aux {I : Type (u+1)} [Finite I] (v : I → Obj.{u})
    (r : ∀ x ∈ a, ∃ i, x.Equiv (v i)) : ¬ SetAtMost V omegaCode a := by
  rintro ⟨F,_,one,sur⟩
  have z (n : ℕ) : ∃ i, v i ∈ a ∧ pairSet (v i) (tick n) ∈ F := by
    obtain ⟨_,hx,h⟩ := sur _ (tick_in n)
    obtain ⟨_,e⟩ := r _ hx
    exact ⟨_,(PSet.Mem.congr_left e).mp hx,(PSet.Mem.congr_left (pairSet_congr e (.refl _))).mp h⟩
  choose f hf p using z
  have inj : Function.Injective f := by
    intro n m h
    have eq := one _ (hf n) _ (tick_in n) _ (tick_in m) (p n) (by rw [h];exact p m)
    rcases lt_trichotomy n m with t|t|t
    · exact (tick_ne _ _ t eq).elim
    · exact t
    · exact (tick_ne _ _ t eq.symm).elim
  let : Finite ℕ := Finite.of_injective f inj
  exact not_finite ℕ

theorem omega_initial (V : Obj.{u}) : SetInitial V omegaCode := by
  intro i hi
  obtain ⟨_,_,v,t⟩ := finite_level hi
  exact omega_initial_aux v (fun _ h => (t.all _).mp h)

theorem omega_ord : OrdinalDomain omegaCode.{u} := ordinal_domain _

end IU1794.Extension.Internal.Ordinary.Total
end

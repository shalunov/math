import FullGuest1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Forcing
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary IU1795.Ordinary.Fourth IU1795.Ordinary.Weight
open IU1795.Ordinary.Normalize IU1795.Ordinary.Cauchy IU1795.Ordinary.Scalar
open IU1795.Ordinary.Banach IU1795.Ordinary.Density
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O : S.{u}}

variable {s : Scene M B} {a b c i j k z f X e m r o D Z K T : S.{u}}
  {d g : Weight.Raw.{u}}
set_option maxHeartbeats 1600000

variable {P : Type u} [Preorder P] {e₀ : Presentation P B}
  {H : FilterOn M P} {m₀ : Interpretation G κ θ}

/-- The clock before deciding the continuum. Only the countable ordinal
presentation from the name model is needed here. -/
theorem preClock (l : Link e₀ H m₀) :
    PresentedOrdinal (segment M ℵ₀) (Trace M N) ∧ Nonempty (Clock (segment M ℵ₀)) := by
  have omega : PresentedOrdinal (segment M ℵ₀) (Trace M N) := by
    simpa only [PresentedOrdinal,PSet.Mem.congr_right (l.oldOrd m₀.count)] using
      (present m₀.model.founded m₀.model.ext m₀.model.omega m₀.count)
  refine ⟨omega,?_⟩
  have size : Ordinal.lift.{0} (Ordinal.type (α := Trace M N) (· < ·)) =
      Ordinal.lift.{u} (Ordinal.type (α := ℕ) (· < ·)) := by
    simp [omega_type m₀.model.naturals,Ordinal.type_nat_lt]
  obtain ⟨iso⟩ := Ordinal.lift_type_eq.{u,0,0}.mp size
  obtain ⟨f,all,lt,unique⟩ := omega
  refine ⟨fun i => f (iso.symm i),fun i => (all _).mpr ⟨_,.refl _⟩,?_,?_⟩
  · intro a h
    obtain ⟨i,u⟩ := (all a).mp h
    exact ⟨iso i,by simpa using u⟩
  intro i j
  exact (lt _ _).trans ⟨fun ⟨k,p,e⟩ =>
    iso.symm.map_rel_iff.mp (show iso.symm i < iso.symm j by rw [(unique _ _).mp e]; exact p),
    fun h => ⟨_,iso.symm.map_rel_iff.mpr h,.refl _⟩⟩

theorem continuumHere (h : Here.powers s (segment M ℵ₀) (segment M κ)) :
    HasContinuum M s.V κ := by
  obtain ⟨y,hy,p,b⟩ := h
  exact ⟨y,hy,fun _ i => (p _ i).trans
    ⟨fun r => PSet.subset_iff.mpr (fun {_} j => r _ j),fun u _ j => PSet.subset_iff.mp u j⟩,b⟩

/-- Compare the literal existential powerset and bijection sentence with
the real-name count, before imposing the latter as a guard. -/
theorem countFromTest (d : Covers e₀)
    (v : ∀ᶠ M in club, ∀ H : FilterOn M P, Evaluation e₀ H κ θ) :
    continuumTest B κ ≤ Full.continuum B κ := by
  by_contra bad
  have nz : ⊥ < continuumTest B κ ⊓ (Full.continuum B κ)ᶜ := by
    apply lt_of_le_not_ge bot_le
    intro z
    apply bad
    calc
      _ = continuumTest B κ ⊓ (Full.continuum B κ ⊔ (Full.continuum B κ)ᶜ) := by
        rw [sup_compl_eq_top,inf_top_eq]
      _ ≤ _ := by rw [inf_sup_left]; exact sup_le inf_le_right (z.trans bot_le)
  obtain ⟨p,hp⟩ := d _ nz
  have tc := smallEach (fun M i => Correct M B P e₀ κ θ (numer i))
    (fun i => treeClub e₀ κ θ (numer i))
  let f : Fml B := .powers (.initial ℵ₀) (.initial κ)
  obtain ⟨M,hc,_,get,ev,num,fm⟩ := cofinal
    ((through p).and (v.and (tc.and (f.sound 0 (fun _ => ord B ℵ₀))))) Set.countable_empty
  obtain ⟨H,hH⟩ := get hc
  have t := ev H
  obtain ⟨G,m,l⟩ := t.witness
  have yes := (l.proj _).mpr ⟨p,hH,hp⟩
  have no := G.noCompl (G.mono inf_le_right yes)
  obtain ⟨ordO,⟨N⟩⟩ := preClock l
  have nr (i : ℕ) : Full.Ref m (check (numer i).ground) (N.tick i) := by
    obtain ⟨h,y⟩ := l.toChart.checkRef (num i).1
    exact ⟨h,(((num i).2 H G m l).trans (numeral N (ordinalDown ordO) i)).symm.trans y⟩
  let s : Scene M B := ⟨G,κ,θ,m,_,l.same,N,nr,fun _ h => ⟨h,l.oldOrd h⟩⟩
  have test := (fm s _ (fun _ => s.ordinal ℵ₀ m.count)).mp (G.mono inf_le_left yes)
  have count := continuumHere ((Runs.powers (Read.initial ℵ₀) (Read.initial κ) :
    Runs s 0 (fun _ => segment M ℵ₀) _ _).mp test)
  exact no ((l.proj _).mpr (t.reflects.mpr ((real_test t (.refl _)).mp count)))

end IU1795.Forcing
end

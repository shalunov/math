import PriceEnergy1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable (L : Rules c W N)
variable {F : Type} [AddCommGroup F] [DecidableEq F] {k : ℕ} {p : Fin k → ℕ × ℕ}
  {u₀ : Site W →₀ F} {l : Finset (Site W)}
open IU179.Packing

variable {Q : S.{u}} [Fintype F]

def Over (Q v a : S.{u}) := ∃ s ∈ V, pairSet a s ∈ Q ∧ Record L v s

theorem overD (hq : Q ∈ V) : Relation c (Over L Q) :=
  fun v a => (((con c hq).edge a.wk (var c)).and (recordD L v.wk (var c))).existsV

theorem sndIn (c : Frame V m) (h : pairSet a b ∈ V) : b ∈ V := by
  have p : ({a,b} : S.{u}) ∈ pairSet a b := PSet.mem_pair.mpr (.inr (.refl _))
  exact c.down (c.down h p) (PSet.mem_pair.mpr (.inr (.refl _)))

theorem overIff (prices : Prices V N Q) (q : Vector V W N F v)
    (read : Reads N v u₀) (a b : ℕ) :
    Over L Q v (rad N a b) ↔ dyad a b ^ 4 ≤ mass L u₀ ^ (4 : ℕ) := by
  constructor
  · rintro ⟨s,_,hs,u⟩
    obtain ⟨i,j,k,p,z,e⟩ := (prices.2 _).mp hs
    obtain ⟨w,r⟩ := groundPair_inj e
    obtain ⟨e₁,e₂⟩ := groundPair_inj w
    have e₃ := tickEq e₁
    have e₄ := tickEq e₂
    subst i j
    have h : Record L v (sheet N p) := by
      simpa only [Record,PSet.Mem.congr_right r] using u
    obtain ⟨f,t⟩ := readPlan L q read h
    obtain ⟨g,eq⟩ := priced L t
    apply z.trans
    rw [← eq,← Real.rpow_natCast,show ((4:ℕ):ℝ) = 4 by norm_num]
    exact energy_le _ _ _ _ (by norm_num) _ g.1
  intro h
  obtain ⟨k,p,f,t,e⟩ := peakPlan L u₀
  have u := (prices.2 _).mpr ⟨a,b,k,p,h.trans_eq e.symm,.refl _⟩
  exact ⟨_,sndIn c (c.down prices.1 u),u,writePlan L q read t⟩

omit [Fintype F] in
theorem mass_nonneg (x : Site W →₀ F) : 0 ≤ mass L x :=
  length_nonneg _ _ _ _ (by norm_num) _

theorem strictIff (prices : Prices V N Q) (q : Vector V W N F v)
    (read : Reads N v u₀) (a b : ℕ) :
    ¬Over L Q v (rad N a b) ↔ mass L u₀ < dyad a b := by
  rw [overIff L prices q read,not_le]
  exact pow_lt_pow_iff_left₀ (mass_nonneg L u₀) (by unfold dyad; positivity) (by decide)

end IU1795.Ordinary.Fourth
end

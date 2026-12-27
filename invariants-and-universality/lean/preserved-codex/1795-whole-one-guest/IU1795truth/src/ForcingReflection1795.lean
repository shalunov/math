import ThroughCondition1795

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

variable {P : Type u} [Preorder P] {e : Presentation P B} {flag : Bool}

def Fml.full (f : Fml B) : B := f.val 0 (fun _ => ord B ℵ₀)

def Guard (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) (flag : Bool) : B :=
  if flag then ⊤ else Full.continuum B κ

def Local (f : Fml B) (κ θ : Cardinal.{u}) (flag : Bool) :=
  ∀ {M : Hull.{u}} (s : Scene M B), OneGuest M s.V κ θ →
    (flag = true → SetInitial s.V (segment M θ)) →
      f.run s 0 (fun _ => segment M ℵ₀)

/-- Reflect a condition forcing failure, with all unbounded quantifiers
evaluated on the entire hereditary Boolean name type. The fragment is
chosen after the proposed countercondition and after the formula. -/
theorem reflect_full (d : Covers e)
    (v : ∀ᶠ M in club, ∀ H : FilterOn M P, Evaluation e H κ θ)
    (w : GuestBySets e κ θ flag) (f : Fml B) (a : Local f κ θ flag) :
    Guard B κ flag ≤ f.full := by
  by_contra bad
  have nz : ⊥ < Guard B κ flag ⊓ f.fullᶜ := by
    apply lt_of_le_not_ge bot_le
    intro z
    apply bad
    calc
      _ = Guard B κ flag ⊓ (f.full ⊔ f.fullᶜ) := by rw [sup_compl_eq_top,inf_top_eq]
      _ ≤ _ := by rw [inf_sup_left]; exact sup_le inf_le_right (z.trans bot_le)
  obtain ⟨p,hp⟩ := d _ nz
  have tc := smallEach (fun M i => Correct M B P e κ θ (numer i))
    (fun i => treeClub e κ θ (numer i))
  unfold GuestBySets at w
  obtain ⟨M,hc,_,get,ev,gen,pres,num,fm⟩ := cofinal
    ((through p).and (v.and (w.and ((present_filter e κ θ).and
      (tc.and (f.sound 0 (fun _ => ord B ℵ₀))))))) Set.countable_empty
  obtain ⟨H,hH⟩ := get hc
  have t := ev H
  obtain ⟨g,_,hg,tr⟩ := (pres H t).2
  obtain ⟨G,m,l⟩ := t.witness
  have yes := (l.proj _).mpr ⟨p,hH,hp⟩
  have no := G.noCompl (G.mono inf_le_right yes)
  obtain ⟨_,card,guests⟩ := gen.2 g hg
  have same : (U M P g).Equiv (extension H) := byNames_eq tr
  have o : OneGuest M (U M P g) κ θ := by
    apply guests
    cases flag
    · exact Or.inr ((real_test t same).mpr (t.reflects.mp
        ((l.proj _).mp (G.mono inf_le_left yes))))
    · exact Or.inl rfl
  obtain ⟨N⟩ := o.2.2.1
  have read (i : ℕ) : Full.Ref m (check (numer i).ground) (N.tick i) := by
    obtain ⟨h,y⟩ := l.toChart.checkRef (num i).1
    exact ⟨h,(((num i).2 H G m l).trans (numeral N (ordinalDown o.1.omega) i)).symm.trans y⟩
  let s : Scene M B := ⟨G,κ,θ,m,_,same.trans l.same,N,read,fun _ h => ⟨h,l.oldOrd h⟩⟩
  exact no ((fm s _ (fun _ => s.ordinal ℵ₀ m.count)).mpr (a s o (fun h => (card h).2)))

end IU1795.Forcing
end

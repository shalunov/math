import SetMinimum1794

/-! Both scoped branches for every ordinary set-generic on the coded
ground poset. The extension is defined solely from V, C, and g. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I P : Type u} [CompleteBooleanAlgebra B] [Preorder P] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

open scoped Ordinal

structure Bridge (e : Presentation P B) (κ θ : Cardinal.{u}) (M : Hull.{u})
    (g : SetObj.{u}) : Prop where
  conditions : axisSet M P ∈ base M
  order : orderSet M P ∈ base M
  generic : g ∈ U M P g
  same : ∃ H : FilterOn M P, Tracks H g ∧ Evaluation e H κ θ ∧
    (U M P g).Equiv (extension H) ∧
    (∀ a : Name B, Own M a → (evalAt (axisSet M P) g (old M (encode e a))).Equiv
      (eval e H a)) ∧
    (HasContinuum M (U M P g) κ ↔ Hit e H (Full.continuum B κ))

def BySets (e : Presentation P B) (κ θ : Cardinal.{u}) (unconditional : Bool) :=
  ∀ᶠ M in club, (M.Countable → ∃ g, GenericSet M P g) ∧
    ∀ g, GenericSet M P g → Bridge e κ θ M g ∧
      (unconditional = true → HasContinuum M (U M P g) κ ∧ SetInitial (U M P g) (segment M θ)) ∧
      (unconditional = true ∨ HasContinuum M (U M P g) κ → Minimum M (U M P g) κ θ)

theorem by_sets (e : Presentation P B) (κ θ : Cardinal.{u}) (b : Bool)
    (h : ∀ᶠ M in club, (M.Countable → Nonempty (FilterOn M P)) ∧
      ∀ H : FilterOn M P, Evaluation e H κ θ ∧
        (b = true → SetInitial (extension H) (segment M θ)) ∧
        (b = true ∨ Continuum e H κ → Result e H κ θ)) : BySets e κ θ b := by
  unfold BySets
  filter_upwards [h,present_filter e κ θ,recover (P := P)] with M hm p r
  constructor
  · intro hc
    obtain ⟨H⟩ := hm.1 hc
    obtain ⟨g,_,hg,_⟩ := (p H (hm.2 H).1).2
    exact ⟨g,hg⟩
  intro g hg
  obtain ⟨H,t⟩ := r g hg
  obtain ⟨v,i,hR⟩ := hm.2 H
  have u := byNames_eq t
  have a := real_test v u
  refine ⟨⟨v.ground.1,(p H v).1,?_,H,t,v,u,fun x hx =>
    (agree t _).trans (v.pairName x hx).2.2,a.trans v.reflects.symm⟩,?_,?_⟩
  · obtain ⟨g',hg',e'⟩ := v.ground.2.2.2.2.1
    have he : g.Equiv g' := by
      apply PSet.Mem.ext
      intro z
      rw [e']
      constructor
      · intro hz
        obtain ⟨q,hq,ez⟩ := (axis_mem P _).mp (PSet.subset_iff.mp hg.1 hz)
        exact ⟨q,(t _ hq).mp ((PSet.Mem.congr_left ez).mp hz),ez⟩
      · rintro ⟨q,hq,ez⟩
        exact (PSet.Mem.congr_left ez).mpr ((t _ (H.inside _ hq)).mpr hq)
    exact (PSet.Mem.congr_right u).mpr ((PSet.Mem.congr_left he).mpr hg')
  · intro hb
    refine ⟨a.mpr (hR (.inl hb)).sizes.continuum,?_⟩
    simpa only [SetInitial,SetAtMost,PSet.Mem.congr_right u] using i hb
  · intro hc
    exact minimum v u (hR (hc.imp_right a.mp))

theorem by_boolean (h : BooleanCase B κ θ) : BySets (positive B) κ θ false := by
  apply by_sets
  filter_upwards [h.2] with M hm
  refine ⟨hm.1,fun H => ⟨(hm.2 H).1, (fun he => by cases he),?_⟩⟩
  exact fun he => (hm.2 H).2 (he.resolve_left (by decide))

theorem by_cohen (h : CohenCase κ θ) : BySets (regular (Add κ)) κ θ true := by
  apply by_sets
  filter_upwards [h.2] with M hm
  exact ⟨hm.1,fun H => ⟨(hm.2 H).1,fun _ => (hm.2 H).2.2.1,fun _ => (hm.2 H).2.2.2⟩⟩

/-- Scope is the same club of transitive ground fragments, now with
ordinary set generics and the universe of all ordinary name values. -/
theorem ordinary_sets_17_9_4 :
    ((∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) →
      let k := (ℵ_ ω₁ : Cardinal.{u})
      CohenCase k (ℵ_ ω) ∧ BySets (regular (Add k)) k (ℵ_ ω) true) ∧
    (∀ κ : Cardinal.{u}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      let t := theta κ.ord.cof
      (∀ (B : Type u) [CompleteBooleanAlgebra B], #(Index B (Color κ)) = κ →
        BooleanCase B κ t ∧ BySets (positive B) κ t false) ∧
      CohenCase κ t ∧ BySets (regular (Add κ)) κ t true) := by
  obtain ⟨jump,all⟩ := ordinary_valuation_17_9_4.{u}
  refine ⟨fun h => ⟨jump h,by_cohen (jump h)⟩,fun κ hk hs hc => ?_⟩
  obtain ⟨b,c⟩ := all κ hk hs hc
  exact ⟨fun B _ hp => ⟨b B hp,by_boolean (b B hp)⟩,c,by_cohen c⟩

end IU1794.Extension.Internal.Ordinary
end

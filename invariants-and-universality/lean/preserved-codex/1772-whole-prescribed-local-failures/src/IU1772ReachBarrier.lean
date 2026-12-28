import IU1772ReachShort
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Reach
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}

variable {Q : InternalForcing M} {G : Set P.Conditions} {m k' : Nat}


theorem not_limited (W : Space N) (om : O ∈ N) (o : Digits O) (idx : Indexed N n)
    (os : O ⊆ n) (ord : OrdinalSet n) (nt : n ∈ t)
    (cl : Closed N t (val P G x)) : ¬Limited P G x := by
  rintro ⟨m,q⟩
  obtain ⟨y,_,u,r⟩ := depth W om o idx os ord nt cl m
  obtain ⟨τ,p,l,_,rfl⟩ := (mem_val P G _ _).mp u
  exact (q.first l).read r

theorem missed (W : Space N) (om : O ∈ N) (o : Digits O) (idx : Indexed N n)
    (os : O ⊆ n) (ord : OrdinalSet n) (nc : n ∈ χ)
    (cm : χ ∈ N) (oc : OrdinalSet χ) (cl : ClosedShort N χ)
    (q : Pow N (prod χ χ) Y) (u : Limited P G A) :
    ∃ z ∈ valid N χ Y, ∀ σ ∈ A, ¬Ceiling.Point N χ z (val P G σ) := by
  obtain ⟨m,h⟩ := u
  obtain ⟨x,_,l,p⟩ := depth W om o idx os ord nc (U := sectionH N χ) cl m
  obtain ⟨z,k,v⟩ := represent W cm oc q l
  refine ⟨z,k,?_⟩
  intro σ sa b
  exact (h.down sa).read (point_single oc v b ▸ p)

theorem section_at (W : Space N) (tm : t ∈ N) (ot : OrdinalSet t) (tc : t ∈ χ)
    (oc : OrdinalSet χ) (cl : ClosedShort N χ) :
    Closed N t (sectionH N χ) ∧
    (sectionH N χ ∈ N → CheckFormula.Replace N (Ceiling.Point N t)) := by
  have b : Closed N t (sectionH N χ) := by
    intro x xm sub h
    obtain ⟨u,ut,m⟩ := h
    exact cl x xm sub ⟨u,oc.1 _ tc _ ut,m⟩
  exact ⟨b,fun h => needs_collection W tm ot h b⟩

def Required (P : InternalForcing M) (G : Set P.Conditions) (t : ZFSet.{u}) :=
  let Np := extension P G
  (∀ x, Closed Np t (val P G x) → ¬Limited P G x) ∧
  (∀ U ∈ Np, Closed Np t U → CheckFormula.Replace Np (Ceiling.Point Np t)) ∧
  ∀ χ ∈ M, t ∈ χ → Stable Np χ →
    (Closed Np t (sectionH Np χ) ∧
      (sectionH Np χ ∈ Np → CheckFormula.Replace Np (Ceiling.Point Np t))) ∧
    ∀ Y, Pow Np (prod χ χ) Y → ∀ A, Limited P G A →
      ∃ z ∈ valid Np χ Y, ∀ σ ∈ A, ¬Ceiling.Point Np χ z (val P G σ)

theorem required_filter (B : GroundZF M) (gen : Generic P G)
    (tr : AllIndexed M (extension P G)) (hn : n ∈ M) (dn : D ∈ n) (hi : i ∈ D)
    (reg : Regular M n) (ht : t ∈ M) (nt : n ∈ t) (ot : OrdinalSet t) : Required P G t := by
  have W := ground_space P B
  have V₀ := generic_space B gen
  have sub := ground_subset_extension P (B.basic.checkFragment P) gen
  have idx := tr (high_index W hn reg dn hi)
  have high : High n n := fun _ l => larger W (W.down hn dn) dn hi hn reg l
  obtain ⟨O,om,o,os⟩ := digits W hn reg.1.1 high dn
  refine ⟨fun _ c => not_limited V₀ (sub om) o idx os reg.1.1 nt c,
    fun _ m c => needs_collection V₀ (sub ht) ot m c,?_⟩
  intro χ cm tc h
  have oc := h.1.1.1
  have cl := h.2.2.2.1
  exact ⟨section_at V₀ (sub ht) ot tc oc cl,fun _ q _ l =>
    missed V₀ (sub om) o idx os reg.1.1 (oc.1 _ tc _ nt) (sub cm) oc cl q l⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Reach
end

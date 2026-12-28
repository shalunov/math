import IU1772PrefixClosure
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable (B : GroundZF M)
variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀


include lbl in
theorem site_iteration (h : Hyp M D L) :
    let U := raw M (A₀).carrier n t e
    ∃ B₀ ∈ M, Book.Scheduled e (books M U t) B₀ ∧
      ∀ R ∈ M, ∃ V' Γ, ∃ d₁ : Iteration A₀ n t e R B₀ V' Γ,
        let Q := stage d₁ d₁.em
        Q.carrier ⊆ U ∧ Fits M e Q.carrier ∧
        (∀ a f, pair a f ∈ Q.carrier ↔ a ∈ (A₀).carrier ∧ f ∈ Short M n (entries e t) ∧
          f ⊆ entries e t ∧ ∀ j (m : j ∈ e), ∀ K, pair j K ∈ B₀ → Admitted d₁ m K a f) ∧
        (∀ a ∈ (A₀).carrier, pair a ∅ ∈ Q.carrier) ∧
        (∀ s (sm : s ∈ M), OrdinalSet s → s ⊆ e → ClosedAt (stage d₁ sm) n) ∧
        ∀ G : Set Q.Conditions, Generic Q G → ∀ s (sm : s ∈ M), OrdinalSet s → s ⊆ e →
          Generic (stage d₁ sm) (trace (stage d₁ sm) Q G) := by
  intro U
  obtain ⟨c,_,_,_,u,_,_,b,bm,k⟩ := bank_size d₀ hi lbl hn ht hy h
  have p := (prefix_closed d₀ hi lbl hn ht hy h).2
  refine ⟨_,bm,k,?_⟩
  intro R rm
  obtain ⟨V',Γ,d⟩ := instantiate (P := A₀) d₀.space h c u rm bm k
  have s : e ⊆ e := fun _ a => a
  have dn := (d₀.true_labels hi lbl).1
  exact ⟨V',Γ,d,bounded d,u.sub d₀.space d.em (stage d d.em).carrier_mem (bounded d),
    fun _ _ => stage_iff d d.em s,
    fun _ a => stage_zero d dn (d.reg.1.1.sub dn) d.em s a,
    fun _ sm o z => closure d h c p sm o z,
    fun _ g _ sm o z => generic d sm s d.ord o z g⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
end

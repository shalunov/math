import WeightRoster1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Weight
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary IU1795.Ordinary.Normalize
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K J L W Y : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}

/-- Scoped transfer from unindexed host codes and weight witnesses.
The test graph and product obstruction come from the original receiver. -/
structure WeightResult (M : Hull.{u}) (V : S.{u}) (κ θ : Cardinal.{u}) : Prop where
  prior : HostResult M V κ θ
  union : UnionClosure V
  choice : InternalChoice V
  weight : ∀ τ, SmallWeight V τ (segment M κ) ↔
    ∃ U ∈ V, BaseFor τ U ∧ SetAtMost V U (segment M κ)
  bases : ∀ N : Clock (segment M ℵ₀), ∀ T, Family V N (segment M κ) T →
    ∃ Y Z r F W L, RosterGraphs V N (segment M κ) T Y Z r F W L
  ordinary : ∃ Rl ∈ V, FullSubsets V (segment M ℵ₀) Rl ∧ SetBijection V (segment M κ) Rl ∧
    ∃ C : ResultCode M V κ Rl, ∀ N : Clock (segment M ℵ₀), ∀ T,
      Family V N (segment M κ) T → shorter V T (segment M (2 ^ κ)) →
      ∃ I ∈ segment M (2 ^ κ), ∃ E D₀ Y, Prepared V N (segment M κ) T I E D₀ Y ∧
        ∃ H : Hosts V, Normalized C I D₀ Y H ∧ rosterObstruction C H θ I D₀ Y

theorem weightResult (c : Frame V m) (u : UnionClosure V) (ac : InternalChoice V)
    (r : HostResult M V κ θ) : WeightResult M V κ θ := by
  have h := r.prior.donor
  have hk := h.cardinals κ (by simp)
  have hp := h.cardinals (2 ^ κ) (by simp)
  obtain ⟨Rl,hr,hp',bij,C,all⟩ := r.ordinary
  refine ⟨r,u,ac,fun _ => weight_iff c ac hk,
    fun _ _ a => simultaneous c u ac h.minimum.kappa hk a,
    Rl,hr,hp',bij,C,fun N T a short => ?_⟩
  obtain ⟨I,hi,E,D₀,Y,s⟩ := prepareRoster c u ac h.minimum.kappa h.minimum.power hk hp a short
  exact ⟨I,hi,E,D₀,Y,s,all N I hi D₀ Y s.presentations⟩

variable {P : Type u} [Preorder P] {e : Presentation P B}

def WeightBySets (e : Presentation P B) (κ θ : Cardinal.{u}) (b : Bool) :=
  ∀ᶠ M in club, (M.Countable → ∃ g, GenericSet M P g) ∧
    ∀ g, GenericSet M P g → Bridge e κ θ M g ∧
      (b = true → HasContinuum M (U M P g) κ ∧ SetInitial (U M P g) (segment M θ)) ∧
      (b = true ∨ HasContinuum M (U M P g) κ → WeightResult M (U M P g) κ θ)

/-- Intersect the original club with the two new name-closure clubs.
The frame comes from this very presentation's bridge and generic set. -/
theorem weightBySets {b : Bool} (h : HostsBySets e κ θ b) : WeightBySets e κ θ b := by
  unfold WeightBySets
  unfold HostsBySets at h
  filter_upwards [h,closedOps (B := B),unions (B := B) κ θ,trimLaw (B := B)]
    with M hm op u law
  refine ⟨hm.1,fun g hg => ?_⟩
  obtain ⟨br,hc,r⟩ := hm.2 g hg
  obtain ⟨H,_,t,s,_⟩ := br.same
  obtain ⟨G,m,l⟩ := t.witness
  have c : Frame (U M P g) m := ⟨s.trans l.same,op⟩
  exact ⟨br,hc,fun h' => weightResult c (u G m _ c) (chooseInternal c (law G)) (r h')⟩

open scoped Ordinal

theorem ordinary_weight_roster_17_9_5 :
    ((∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) →
      let k := (ℵ_ ω₁ : Cardinal.{u})
      IU1794.Extension.Internal.Ordinary.CohenCase k (ℵ_ ω) ∧
        WeightBySets (regular (Add k)) k (ℵ_ ω) true) ∧
    (∀ κ : Cardinal.{u}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      let t := theta κ.ord.cof
      (∀ (B : Type u) [CompleteBooleanAlgebra B], #(Index B (Color κ)) = κ →
        BooleanCase B κ t ∧ WeightBySets (positive B) κ t false) ∧
      IU1794.Extension.Internal.Ordinary.CohenCase κ t ∧ WeightBySets (regular (Add κ)) κ t true) := by
  obtain ⟨jump,all⟩ := ordinary_host_normalization_17_9_5.{u}
  constructor
  · intro h
    obtain ⟨k,s⟩ := jump h
    exact ⟨k,weightBySets s⟩
  intro κ hk hs hc
  obtain ⟨b,k,s⟩ := all κ hk hs hc
  refine ⟨fun B _ h => ?_,k,weightBySets s⟩
  obtain ⟨a,t⟩ := b B h
  exact ⟨a,weightBySets t⟩

end IU1795.Ordinary.Weight
end

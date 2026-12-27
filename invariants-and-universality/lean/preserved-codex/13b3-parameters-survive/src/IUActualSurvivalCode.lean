import IUActualSurvivalPoints
import IUActualSurvivalTag
import IUActualSurvivalFilter
import IUActualSurvivalEvaluate

/-! Coding and recovering the actual generic extension parameters.
The first ordinal interval retains a ground code. The next interval is
indexed by a ground enumeration of conditions. No genericity over the
decoding structure is required. -/

noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Mark IUActualGroundForcing
universe u

open CutTemplate Inner
open scoped Ordinal

variable {θ : Ordinal.{u}} {B Q : ZFSet.{u}} {C : ZFSet.{u} → Prop}

/-- Elementary consequences of the ordinal and set operations of a ground. -/
structure Height (θ : Ordinal.{u}) : Prop where
  lim : Order.IsSuccLimit θ
  infinite : ω < θ
  add : ∀ a < θ, ∀ b < θ, a+b < θ

def relativeWorld (o : Height θ) (h : Points θ B C) : World.{u} where
  arena := groundArena observed B o.lim
  schemes := groundSchemes observed B o.lim h.cuts
  level := levels
  H := observed
  θ := θ
  lim := o.lim
  infinite := o.infinite
  ord := fun _ => observed.toZFSet_mem_iff B
  cover := by
    intro x y hx hy
    obtain ⟨i,hi,l,r,e⟩ := parameters_below observed B o.lim h.cuts
      ⟨x,hx⟩ (fun _ : Fin 1 => ⟨y,hy⟩)
    exact ⟨_,observed.mem_of_lt _ hi,observed.transitive _ _,l,r 0,e⟩

theorem predicate_mem (o : Height θ) {δ : Ordinal.{u}} (hd : δ < θ) (h : B ⊆ δ.toZFSet) :
    B ∈ levels B θ := by
  have s : B ⊆ levels B δ := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp (h hx)
    exact (observed.toZFSet_mem_iff _).mpr hi
  have eq : B ∩ levels B δ = B :=
    ZFSet.ext fun _ => ZFSet.mem_inter.trans ⟨And.left,fun hx => ⟨hx,s hx⟩⟩
  have t := observed.predicate_mem_succ B δ
  rw [eq] at t
  exact observed.monotone B (o.lim.add_one_lt hd).le t

def joinCode (B : ZFSet.{u}) (δ d : Ordinal.{u}) (T : ZFSet.{u}) :=
  B ∪ suffix δ d T

variable {δ d : Ordinal.{u}} {T : ZFSet.{u}}

theorem join_bound (h : B ⊆ δ.toZFSet) : joinCode B δ d T ⊆ (δ+d).toZFSet := by
  intro z hz
  rcases ZFSet.mem_union.mp hz with h'|h'
  · obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp (h h')
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hi.trans_le le_self_add)
  · exact (ZFSet.mem_sep.mp h').1

theorem recover_code (o : Height θ) (hq : Points θ Q C)
    (hδ : δ < θ) (hd : d < θ) (hB : B ⊆ δ.toZFSet) (hT : T ⊆ d.toZFSet)
    (eq : Q = joinCode B δ d T) :
    B ∈ levels Q θ ∧ T ∈ levels Q θ ∧ levels B θ ⊆ levels Q θ := by
  let U := relativeWorld o hq
  have hQ : Q ∈ U.X := predicate_mem o (o.add _ hδ _ hd) (eq.symm ▸ join_bound hB)
  have b : B ∈ U.X := by
    have h := U.index_mem (a := δ) hδ
    let φ : language.Formula (Fin (1+1)) := Relations.formula₂ Rel.mem (.var 0) (.var 1)
    obtain ⟨s,hs⟩ := U.separation ⟨_,h⟩ ![⟨_,hQ⟩] φ
    have full (z : U.X) : z.val ∈ s.val ↔ z.val ∈ δ.toZFSet ∧ z.val ∈ Q := hs z
    have e : s.val = B := by
      apply ZFSet.ext
      intro z
      constructor
      · intro hz
        obtain ⟨l,r⟩ := (full ⟨_,U.tr.mem_trans hz s.prop⟩).mp hz
        rw [eq] at r
        exact (ZFSet.mem_union.mp r).resolve_right fun g => suffix_disjoint g l
      · intro hz
        apply (full ⟨_,U.tr.mem_trans (hB hz) h⟩).mpr
        exact ⟨hB hz,eq.symm ▸ ZFSet.mem_union.mpr (.inl hz)⟩
    exact e ▸ s.prop
  refine ⟨b,U.unsuffix_mem o.add hδ hd hQ hT ?_,U.classFor_subset ⟨_,b⟩⟩
  intro i hi
  rw [eq,joinCode,ZFSet.mem_union,suffix_read]
  have n : (δ+i).toZFSet ∉ B :=
    fun g => not_lt_of_ge le_self_add (Ordinal.toZFSet_mem_toZFSet_iff.mp (hB g))
  simp only [n,hi,false_or,true_and]

variable {M τ e : ZFSet.{u}} (P : InternalForcing M) (G : Set P.Conditions)

def parameters (τ : ZFSet.{u}) (γ d : Ordinal.{u}) (e : ZFSet.{u}) :=
  ZFSet.pair (ZFSet.pair P.carrier P.orderCode)
    (ZFSet.pair τ (ZFSet.pair γ.toZFSet (ZFSet.pair d.toZFSet e)))

theorem parameters_mem (base : GroundBase M) (hτ : τ ∈ M)
    {γ : Ordinal.{u}} (hγ : γ.toZFSet ∈ M) (hd : d.toZFSet ∈ M) (he : e ∈ M) :
    parameters P τ γ d e ∈ M :=
  base.pair (base.pair P.carrier_mem P.order_mem)
    (base.pair hτ (base.pair hγ (base.pair hd he)))

theorem recover_value (o : Height θ) (hq : Points θ Q C)
    (hδ : δ < θ) (hd : d < θ) (hB : B ⊆ δ.toZFSet)
    {γ : Ordinal.{u}} (params : parameters P τ γ d e ∈ levels B θ)
    (ls : Lists P d e) (eq : Q = joinCode B δ d (indices P G d e)) :
    filterSet P G ∈ levels Q θ ∧ val P G τ ∈ levels Q θ := by
  obtain ⟨_,hi,sub⟩ := recover_code o hq hδ hd hB (indices_subset P G d e) eq
  obtain ⟨hc,_,ht,_,hi',he⟩ := packed_parameters P (observed.transitive Q θ) (sub params)
  have s := groundSchemes observed Q o.lim hq.cuts
  have hg := filter_mem P G s ls hc hi' he hi
  exact ⟨hg,evaluated_mem P G s hc hg ht⟩

/-- The joined ordinal code exists by Separation in the intermediate
generic model, before any ground indiscernibles are transferred to its hierarchy. -/
theorem code_mem (o : Height θ) (h : Points θ B C)
    (hg : Generic P G) (sub : levels B θ ⊆ M) (hδ : δ < θ) (hd : d < θ)
    (hB : B ⊆ δ.toZFSet) (cp : P.carrier ∈ levels B θ) (co : P.orderCode ∈ levels B θ)
    (he : e ∈ levels B θ) :
    joinCode B δ d (indices P G d e) ∈
      extension (restrict P (observed.transitive B θ) cp co) G := by
  let F := restrict P (observed.transitive B θ) cp co
  have gf := restrict_generic P (observed.transitive B θ) cp co sub hg
  have s := groundSchemes observed B o.lim h.cuts
  have up := ground_subset F s.check gf
  have b := predicate_mem o hδ hB
  let U := genericWorld observed B o.lim o.infinite h.cuts F gf b
  have hi : indices P G d e ∈ U.X :=
    indices_mem P G U.schemes (up cp) (U.index_mem hd) (up he) (generic_mem F s.check gf)
  exact U.join (up b) (U.suffix_mem o.add hδ hd hi)

end IU.CardinalFoundation.Survival

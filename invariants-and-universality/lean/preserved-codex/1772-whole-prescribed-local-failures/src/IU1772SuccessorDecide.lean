import IU1772SuccessorFlatten
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Successor
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem generic_decide (W : Space M) (hn : n ∈ M) (o : OrdinalSet n)
    (idx : Indexed M P.carrier) (closed : ClosedAt P n)
    (hf : F ∈ M) (ht : t ∈ M) (hj : j ∈ M) (hx : x ∈ t)
    (sg : g ∈ support M n t j) {G : Set P.Conditions} (gen : Generic P G)
    {p : P.Conditions} (hp : p ∈ G) :
    ∃ q ∈ G, P.le q p ∧ Decides P.carrier P.orderCode F t j x q.val g := by
  have v := (((((two (W.down ht hx) (short_iff.mp sg).2.1).cons hj).cons ht).cons hf).cons
    P.order_mem).cons P.carrier_mem
  obtain ⟨X,xm,k⟩ := select W P.carrier_mem v (decidesTest W (parameter v 0)
    (parameter v 1) (parameter v 2) (parameter v 3) (parameter v 4)
    (parameter v 5) input (parameter v 6))
  have den (r : P.Conditions) : ∃ s, P.le s r ∧ s.val ∈ X := by
    obtain ⟨s,l,d⟩ := decide_support W hn o idx closed hf ht hj hx sg r
    exact ⟨s,l,(k _).mpr ⟨s.property,d⟩⟩
  obtain ⟨r,rp,a⟩ := gen.meets xm (fun _ h => ((k _).mp h).1) den
  obtain ⟨q,hq,l,b⟩ := gen.directed hp rp
  exact ⟨q,hq,l,fun y hy z hz m => decided_mono b (((k _).mp a).2 y hy z hz m)⟩

variable (d₁ : Iteration P n t e R B₀ V Γ)
include d₁
theorem strengthen {im : i ∈ M} (s : i ⊆ e) (oi : OrdinalSet i)
    (h : pair a f ∈ (Prefix.stage d₁ im).carrier) (p : b ∈ P.carrier)
    (l : pair b a ∈ P.orderCode) :
    pair b f ∈ (Prefix.stage d₁ im).carrier ∧
    pair (pair b f) (pair a f) ∈ (Prefix.stage d₁ im).orderCode := by
  obtain ⟨_,hf,m,_⟩ := (stage_iff d₁ im s).mp h
  have x := assemble d₁ s oi p hf m (fun _ _ _ _ u _ _ v => ⟨_,_,h,l,fun _ k => k,u,v⟩)
  exact ⟨x,(stage_order d₁ x h).mpr ⟨l,fun _ k => k⟩⟩

theorem negative_pull {im : i ∈ M} (h : pair a f ∈ (Prefix.stage d₁ im).carrier)
    (neg : Neg P.carrier P.orderCode H z a) :
    Neg (Prefix.stage d₁ im).carrier (Prefix.stage d₁ im).orderCode
      (pull M X (Prefix.stage d₁ im).carrier H) z (pair a f) := by
  rintro r hr l ⟨q,hq,m,u⟩
  obtain ⟨b,hb,g,_,rfl⟩ := mem_prod.mp (bounded d₁ hr)
  obtain ⟨c,hc,k,_,rfl⟩ := mem_prod.mp (bounded d₁ hq)
  exact neg b hb ((stage_order d₁ hr h).mp l).1
    ⟨c,hc,((stage_order d₁ hr hq).mp m).1,(split_iff.mp (rel_pair.mp u).2.2).2.2⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Successor
end

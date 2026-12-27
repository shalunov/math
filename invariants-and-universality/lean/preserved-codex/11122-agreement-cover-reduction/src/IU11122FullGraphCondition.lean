import IU11122TotalGraphFormula

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

/-- Parameter slots 0, 1, 2 contain the function, the rational
pool, and its comparison table. Bind the full carrier, then one cut. -/
def FullLineFormula : Formula :=
  Syntax.ex (Syntax.both (TotalGraphFormula 1 0 0)
    (.all (Syntax.iffF (.mem 0 1) (LineCutFormula 3 4 0))))

theorem full_line_holds (V : ZFCModel.{0}) (e : Nat → V.obj)
    (ord : SignedOrderTable V (e 1) (e 2)) :
    FullLineFormula.holds V.mem e ↔
    ∃ S, V.Map (e 0) S S ∧ ∀ y, V.mem y S ↔ SignedCut V y := by
  rw [FullLineFormula,Syntax.holds_ex V.toSets]
  apply exists_congr
  intro S
  rw [Syntax.holds_both V.toSets,total_graph_holds V]
  refine and_congr Iff.rfl ?_
  rw [Formula.holds]
  apply forall_congr'
  intro y
  rw [Syntax.holds_iff V.toSets,line_cut_holds V (push y (push S e)) 3 4 0 ord]
  rfl

variable {ord : Forcing.Order V.toSets} (P : Presentation ord) {G : Set V.obj}
    (gen : Generic ord G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

theorem checked_signed_order (tab : SignedOrderTable V Q L) :
    SignedOrderTable 𝓔 (ι Q) (ι L) := by
  refine ⟨checked_signed_pool P gen tab.1,?_,?_⟩
  · intro t mt
    obtain ⟨r,mr,rfl⟩ := (old_members P gen _ _).mp mt
    obtain ⟨q,s,mq,ms,rfl⟩ := tab.2.1 _ mr
    exact ⟨ι q,ι s,(old_iff P gen _ _).mpr mq,(old_iff P gen _ _).mpr ms,old_ordered P gen q s⟩
  intro u v mu mv
  obtain ⟨q,mq,rfl⟩ := (old_members P gen _ _).mp mu
  obtain ⟨s,ms,rfl⟩ := (old_members P gen _ _).mp mv
  have eq : ι (V.ordered q s) = (𝓔).ordered (ι q) (ι s) := old_ordered P gen q s
  unfold Sets.atPair
  rw [← eq]
  apply (old_iff P gen (V.ordered q s) L).trans
  exact (tab.2.2 q s mq ms).trans
    (lessQ_check_iff P gen ((tab.1 _).mp mq) ((tab.1 _).mp ms)).symm

theorem total_name_iff (tab : SignedOrderTable V Q L)
    (aq : Checked V P.carrier Q a) (al : Checked V P.carrier L l) (τ : V.obj) :
    FullLineFormula.holds gen.mem (gen.name ∘ push τ (push a (V.env l))) ↔
      ∃ Y, (𝓔).Map (gen.name τ) Y Y ∧ ∀ y, (𝓔).mem y Y ↔ SignedCut 𝓔 y := by
  have t := checked_signed_order P gen tab
  rw [check_eq P gen aq,check_eq P gen al] at t
  exact full_line_holds 𝓔 (gen.name ∘ push τ (push a (V.env l))) t

/-- Extract a common condition for totality directly from truth in one
extension. No condition or name is requested from the graph's caller. -/
theorem full_graph_condition {Y f : (𝓔).obj}
    (hy : ∀ y, (𝓔).mem y Y ↔ SignedCut 𝓔 y) (mf : (𝓔).Map f Y Y) :
    ∃ τ p, gen.name τ = f ∧ p ∈ G ∧ ord.valid p ∧ FullGraphBelow P p τ := by
  obtain ⟨τ,rfl⟩ := as_name gen f
  obtain ⟨Q,L,tab⟩ := signed_order_table V
  obtain ⟨a,aq⟩ := labels_total V P.carrier Q
  obtain ⟨l,al⟩ := labels_total V P.carrier L
  have h := (total_name_iff P gen tab aq al τ).mpr ⟨_,mf,hy⟩
  obtain ⟨p,gp,force⟩ := (satisfaction P gen FullLineFormula _).mp h
  refine ⟨τ,p,rfl,gp,gen.valid p gp,?_⟩
  intro G' gen' g'p
  exact (total_name_iff P gen' tab aq al τ).mp
    ((satisfaction P gen' FullLineFormula _).mpr ⟨p,g'p,force⟩)

end
end IU11122

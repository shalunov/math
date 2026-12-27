import CohenCardinals1794

/-! Finite condition graphs are the keys. Reverse inclusion and the bit relation are constructed in the ground. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

open IU1637Cohen
variable {κ : Cardinal.{u+1}} {O : Obj.{u}} {k : Add κ → Obj.{u}}
  {v : Carrier κ → Obj.{u}} {w : Carrier ℵ₀ × Bool → Obj.{u}}

def graphKey (v : Carrier κ → Obj.{u}) (w : Carrier ℵ₀ × Bool → Obj.{u}) (p : Add κ) :
    Obj.{u} := .mk p.graph fun a => pairSet (v a.val.1.1) (w (a.val.1.2,a.val.2))

def finiteConditions (v : Carrier κ → Obj.{u}) (w : Carrier ℵ₀ × Bool → Obj.{u}) :
    Obj.{u} := .mk (Add κ) (graphKey v w)

theorem graph_bit (a : Enumeration K v) (b : Enumeration O w) (p : Add κ) (i n t) :
    pairSet (v i) (w (n,t)) ∈ graphKey v w p ↔ ((i,n),t) ∈ p.graph := by
  rw [PSet.mem_def]
  constructor
  · rintro ⟨⟨⟨⟨x,y⟩,z⟩,h⟩,e⟩
    obtain ⟨u,l⟩ := groundPair_inj e
    have : i = x := a.inj _ _ u
    obtain ⟨r,s⟩ : n = y ∧ t = z := Prod.mk.inj (b.inj _ _ l)
    rwa [this,r,s]
  · exact fun h => ⟨⟨_,h⟩,.refl _⟩

theorem Ground.add_graph_order (d : Ground V) (a : Enumeration K v) (b : Enumeration O w)
    (hc : finiteConditions v w ∈ V) :
    ∃ R ∈ V, OrderCode (finiteConditions v w) R (graphKey v w) := by
  let h (x y : Obj.{u}) := ∀ z ∈ y, z ∈ x
  have fm : Binary V h := by unfold Binary h; ground_formula
  have ex : Compatible h := by
    intro x y z s eq r t
    simpa only [h,PSet.Mem.congr_right eq,PSet.Mem.congr_right r] using t
  obtain ⟨_,hr,_,m⟩ := d.relation hc hc h fm ex
  have mem (p : Add κ) : graphKey v w p ∈ finiteConditions v w :=
    PSet.mem_def.mpr ⟨p,.refl _⟩
  refine ⟨_,hr,fun _ => PSet.mem_def,fun p q => ?_⟩
  rw [m _ (mem p) _ (mem q),IU1637Cohen.le_def]
  constructor
  · rintro u ⟨⟨i,n⟩,t⟩ r
    exact (graph_bit a b p _ _ _).mp (u _ ((graph_bit a b q _ _ _).mpr r))
  · intro e z hz
    obtain ⟨i,eq⟩ := PSet.mem_def.mp hz
    exact PSet.mem_def.mpr ⟨⟨_,e i.property⟩,eq⟩

theorem Ground.add_graph_bits (d : Ground V) (a : Enumeration K v) (b : Enumeration O w)
    (hk : K ∈ V) (ho : O ∈ V) (hc : finiteConditions v w ∈ V) :
    ∃ H, CohenBits V K O H (graphKey v w) v w := by
  obtain ⟨T,ht,r⟩ := d.product hk ho
  have fm : Binary V (fun x p => x ∈ p) := by unfold Binary; ground_formula
  obtain ⟨_,hh,_,m⟩ := d.relation ht hc _ fm (fun _ _ _ _ ex ep =>
    ((PSet.Mem.congr_left ex).trans (PSet.Mem.congr_right ep)).mp)
  refine ⟨_,hh,a,b,fun p i n t => ?_⟩
  exact (m _ ((r _).mpr ⟨_,a.inside i,_,b.inside (n,t),.refl _⟩)
    _ (PSet.mem_def.mpr ⟨p,.refl _⟩)).trans (graph_bit a b p _ _ _)

end IU1794.Extension.Internal.Ordinary.Total
end

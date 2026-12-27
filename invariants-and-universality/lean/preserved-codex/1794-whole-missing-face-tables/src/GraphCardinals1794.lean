import GraphOrder1794

/-! For finite graph keys, the coded Add order supplies the incidence itself. The generic filter does not change. -/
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

theorem graph_cardinals_17_9_4 (d : Ground V) (coll : Collection V)
    (s : SingularData V K M) (q : GroundPower V K Q) (ho : omegaCode ∈ K)
    (co : ¬Cofinal V omegaCode K) (a : Enumeration K v) (b : Enumeration omegaCode w)
    (hc : finiteConditions v w ∈ V) :
    ∃ R ∈ V, OrderCode (finiteConditions v w) R (graphKey v w) ∧
      ∀ g, SetGeneric V (finiteConditions v w) R g →
        PartitionCount V (finiteConditions v w) R K ∧
        PreservedPower V (finiteConditions v w) g K Q ∧
        RealSize (byNames V (finiteConditions v w) g) omegaCode K := by
  obtain ⟨R,hr,o⟩ := d.add_graph_order a b hc
  obtain ⟨_,bits⟩ := d.add_graph_bits a b s.ground (d.trans s.ground ho) hc
  exact ⟨_,hr,o,fun _ gen => cohen_cardinals_17_9_4 d coll hc hr o gen s q ho co bits⟩

def taggedColumns : Carrier (ℵ₀ : Cardinal.{u+1}) × Bool ≃ Carrier ℵ₀ := by
  apply Classical.choice
  apply Cardinal.eq.mp
  simp only [Carrier,mk_prod,mk_ord_toType,mk_bool,lift_ofNat,lift_uzero]
  exact mul_eq_left le_rfl (show 2 ≤ (ℵ₀ : Cardinal.{u+1}) by simp) two_ne_zero

def bitLabel (a : Carrier ℵ₀ × Bool) : Obj.{u} :=
  ordLabel (ℵ₀ : Cardinal.{u+1}).ord (taggedColumns a)

theorem bit_enum : Enumeration omegaCode.{u} bitLabel := by
  have t := ordinal_enum (ℵ₀ : Cardinal.{u+1}).ord
  refine ⟨fun x => ?_,fun _ _ h => taggedColumns.injective (t.inj _ _ h)⟩
  unfold omegaCode bitLabel
  rw [t.all]
  exact ⟨fun ⟨i,h⟩ => ⟨taggedColumns.symm i,by rw [taggedColumns.apply_symm_apply];exact h⟩,
    fun ⟨_,h⟩ => ⟨_,h⟩⟩

open IU1632 in
theorem raw_cardinals_17_9_4 (d : Ground V) (coll : Collection V)
    (hc : keys (Add κ) ∈ V) (hr : orderGraph (Add κ) ∈ V)
    (gen : SetGeneric V (keys (Add κ)) (orderGraph (Add κ)) g)
    (s : SingularData V (ordPreset κ.ord) M) (q : GroundPower V (ordPreset κ.ord) Q)
    (ho : omegaCode ∈ ordPreset κ.ord) (co : ¬Cofinal V omegaCode (ordPreset κ.ord))
    (hh : H ∈ V)
    (entry : ∀ (p : Add κ) i n b, tag3 (ordLabel κ.ord i) (bitLabel (n,b)) (Raw.label p) ∈ H ↔
      ((i,n),b) ∈ p.graph) :
    PartitionCount V (keys (Add κ)) (orderGraph (Add κ)) (ordPreset κ.ord) ∧
    PreservedPower V (keys (Add κ)) g (ordPreset κ.ord) Q ∧
    RealSize (byNames V (keys (Add κ)) g) omegaCode (ordPreset κ.ord) :=
  cohen_cardinals_17_9_4 d coll hc hr raw_order gen s q ho co
    (show CohenBits V _ _ H _ _ _ from ⟨hh,ordinal_enum _,bit_enum,entry⟩)

end IU1794.Extension.Internal.Ordinary.Total
end

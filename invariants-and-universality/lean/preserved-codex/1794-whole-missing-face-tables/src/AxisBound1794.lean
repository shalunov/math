import BethLimit1794

/-! The ground function set from the previous sites to M, and the product after adjoining it, stay strictly below the old beth limit. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {Θ : Obj.{u}}

theorem BethOmega.times (h : BethOmega V M Θ) (d : Ground V)
    (ha : a ∈ V) (hb : b ∈ V) (u : Short V Θ a) (v : Short V Θ b)
    (ht : T ∈ V) (pr : Cartesian a b T) : Short V Θ T := by
  obtain ⟨hv,o,_,lim⟩ := h.properties d
  obtain ⟨_,hi,f⟩ := u
  obtain ⟨_,hj,g⟩ := v
  have iv := d.trans hv hi
  have jv := d.trans hv hj
  obtain ⟨_,hp,r⟩ := d.product iv jv
  exact Short.down (d.short_product o hv lim hi hj hp r) d hv ht hp
    (d.cart_le ha hb iv jv ht hp pr r f g)

theorem BethOmega.function_size (h : BethOmega V M Θ) (d : Ground V)
    (ha : a ∈ V) (u : Short V Θ a) (hy : Y ∈ V)
    (space : FullFunctions V a M Y) : Short V Θ Y := by
  obtain ⟨hv,_,hm,lim⟩ := h.properties d
  have mv := d.trans hv hm
  obtain ⟨T,ht,pr⟩ := d.product ha mv
  obtain ⟨_,hi,f⟩ := h.times d ha mv u ⟨_,hm,d.self_le mv⟩ ht pr
  obtain ⟨_,hp,p⟩ := d.power ht
  obtain ⟨_,hs,r,m⟩ := lim _ hi
  have le := d.power_le (d.trans hv hi) ht hs hp r p f
  refine Short.down m d hv hy hs (d.compose hy hp hs (d.inclusion hy hp ?_) le)
  apply PSet.subset_iff.mpr
  intro x hx
  have xv := d.trans hy hx
  exact (p _ xv).mpr (PSet.subset_iff.mpr fun z h => (pr z).mpr (((space _ xv).mp hx).1 _ h))

theorem Short.to_le (u : Short V Θ a) (d : Ground V) (ht : Θ ∈ V)
    (o : OrdinalDomain Θ) (ha : a ∈ V) : SetAtMost V a Θ := by
  obtain ⟨_,hi,v⟩ := u
  have iv := d.trans ht hi
  exact d.compose ha iv ht v (d.inclusion iv ht (PSet.subset_iff.mpr fun _ h => o.trans hi h))

theorem Short.increase (u : Short V Θ a) (o : OrdinalDomain K) (h : Θ ∈ K) :
    Short V K a := by
  obtain ⟨_,hi,v⟩ := u
  exact ⟨_,o.trans h hi,v⟩

open IU1632
variable {I : Type (u+1)} {X : I → Type (u+1)} {s₀ : Spaces.{u}}
variable {l₀ : Coordinates X}

def AxisBound (V Θ : Obj.{u}) (X : I → Type (u+1)) :=
  ∀ i, ∃ a ∈ V, ∃ v : X i → Obj.{u}, Enumeration a v ∧ SetAtMost V a Θ

structure Weighted (V M Θ : Obj.{u}) (c : Coordinates X) : Prop where
  nodes : c.nodes ∈ V
  ports : c.ports ∈ V
  edges : c.edges ∈ V
  point : Nonempty (Tuple X)
  small : Short V Θ c.nodes
  axes : AxisBound V Θ X
  height : ∃ W ∈ V, SetFunction c.nodes M W ∧ c.noMajorant V M W

end IU1794.Extension.Internal.Ordinary.Total
end

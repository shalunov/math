import IU1772SingularsOmega
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Singulars
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem cardinalize (W : Space N) (rm : r ∈ N) (ir : Infinite N r) (xm : X ∈ N)
    (lt : ∃ j ∈ r, Below N X j) :
    ∃ a ∈ r, Initial N a ∧ EqualSize N X a := by
  obtain ⟨a,⟨ar,b,m⟩,_⟩ := ir.1.1.least lt
  have idx := self_index W rm ir
  have ia := indexed_part W idx ir.1.1 ar
  have ix := indexed_below W ia xm b
  have o := ir.1.1.sub ar
  have init : Initial N a :=
    ⟨o,fun j k w => m _ k (compose_injections W xm ia.1 (W.down ia.1 k) b w)⟩
  have d : Defined N a X Unused := by
    intro U um
    exact relation W (W.prod ia.1 um) xm (two xm um) _
      (splitTest W Slot.new.up
        (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) i f => Unused i f w.1)
        (Test.every W Slot.new.up (Test.edge W Slot.new Slot.new.up.up.up Slot.new.up).not))
  have step : ∀ i ∈ a, ∀ f ∈ N, Governed i X f Unused → ∃ z ∈ X, Unused i f z := by
    intro i k f fm g
    by_contra! h
    apply m _ k
    refine section_below W (indexed_part W ia o k) xm fm ⟨g.1,?_⟩
    intro z l
    by_contra! j
    exact h z l j
  obtain ⟨f,fm,g⟩ := recursive W ia.1 o ix d step
  refine ⟨a,ar,init,bernstein W xm ia.1 b ⟨f,fm,g.1,?_⟩⟩
  intro i j z p q
  obtain ⟨l,k⟩ := pair_mem_prod.mp (g.1.1 p)
  have r₁ := (pair_mem_prod.mp (g.1.1 q)).1
  rcases o.2.2 _ l _ r₁ with v|v|v
  · exact (g.2 _ r₁ _ q _ v (part_pair.mpr ⟨p,v,k⟩)).elim
  · exact v
  exact (g.2 _ l _ p _ v (part_pair.mpr ⟨q,v,k⟩)).elim

theorem small_power (W : Space N) (rm : r ∈ N) (ir : Infinite N r)
    (am : a ∈ N) (bm : b ∈ N) (ab : a ⊆ b)
    (sr : s ∈ r) (sz : PowerSize N b s) :
    ∃ c ∈ r, Initial N c ∧ PowerSize N a c := by
  obtain ⟨X,pc⟩ := W.power am
  obtain ⟨Y,ym,h,f,fm,v,_⟩ := sz
  have py : Pow N b Y := by
    refine ⟨ym,fun z => ⟨fun k => ⟨W.down ym k,?_⟩,fun k =>
      (h z k.1).mpr (fun _ l => k.2 l)⟩⟩
    exact fun _ l => (h z (W.down ym k)).mp k _ l
  have xy := power_inj W am bm pc py (identity_below W am ab)
  have xs := compose_injections W pc.1 ym (W.down rm sr) xy ⟨_,fm,v⟩
  obtain ⟨d,k,p,q⟩ := cardinalize W rm ir pc.1 ⟨s,sr,xs⟩
  refine ⟨_,k,p,X,pc.1,?_,q⟩
  intro z m
  exact ⟨fun l _ y => ((pc.2 _).mp l).2 y,fun l => (pc.2 _).mpr ⟨m,fun _ y => l _ y⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Singulars
end

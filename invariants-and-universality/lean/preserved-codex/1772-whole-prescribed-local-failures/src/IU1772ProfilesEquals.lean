import IU1772ProfilesRows
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Profiles
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem equal_scheme (W : Space M) (c : Capacity M n t e) {v : El e → ZFSet.{u}}
    (u : Fits M t U) (g : Encoded M v) (b : ∀ j, v j ∈ U) :
    Scheme M t e (fun i j => v i = v j) := by
  have em := c.upper.tm
  obtain ⟨F,fm,y⟩ := g
  let A := pairSep (fun i j => ∃ x ∈ U, pair i x ∈ F ∧ pair j x ∈ F) e e
  have v' := two u.1 fm
  have am : A ∈ M := relation W em em v' _ (Test.someIn W (parameter v' 0).up.up
    ((Test.edge W Slot.new.up.up Slot.new (parameter v' 1).up.up.up).and
      (Test.edge W Slot.new.up Slot.new (parameter v' 1).up.up.up)))
  have eq (k) (ke : k ∈ e) (i j : El e) : pair k (pair i.val j.val) ∈ prod e A ↔ v i = v j := by
    rw [pair_mem_prod,and_iff_right ke,rel_pair,and_iff_right i.property,and_iff_right j.property]
    exact ⟨fun ⟨x,_,p,q⟩ => ((y i x).mp p).symm.trans ((y j x).mp q),
      fun l => ⟨_,b i,(y i _).mpr rfl,(y j _).mpr l⟩⟩
  refine ⟨_,_,⟨W.prod em am,fun k ke => ⟨_,u,v,⟨_,fm,y⟩,b,eq k ke⟩⟩,empty_mem W em,
    fun _ _ => ⟨_,c.upper.nt,fun _ _ h => (notMem_empty _ h).elim⟩,?_⟩
  intro z _ nz _ _
  obtain ⟨x,p⟩ := nz
  exact ⟨_,p,fun l m _ i _ s => ((eq l (c.upper.rt.1.1.1 _ z.property _ m) z i).mp s).symm⟩

theorem letters_size (W : Space M) (h : Hyp M D L) (c : Capacity M n t e) (dt : D ∈ t)
    (hi : i ∈ D) (te : Next M t e) : Fits M t (letters t) := by
  have tm := c.lower.tm
  have m := insert_mem W tm tm
  have v := closed_segment W h c.upper.idx c.upper.reg dt hi (c.index W) te te.1
  have p : Fits M t (insert t t) := ⟨m,to_previous W c.upper.tm te m v⟩
  exact p.prod W tm c.upper.sq ⟨tm,identity_below W tm (fun _ k => k)⟩

theorem tier_size (W : Space M) (h : Hyp M D L) (c : Capacity M n t e)
    (am : a ∈ M) (fm : f ∈ M) (p : Tier M e t k a f) (s : k ⊆ t) :
    SmallIn M t a ∧ SmallIn M t f := by
  have inc {u} (b : SmallIn M k u) : SmallIn M t u := by
    obtain ⟨i,j,l⟩ := b
    exact ⟨_,s j,l⟩
  have z : Tier M e t t a f := ⟨p.1,p.2.1,inc p.2.2.1,
    fun x y => ⟨(p.2.2.2 x y).1,inc (p.2.2.2 x y).2⟩⟩
  exact ⟨z.2.2.1,lower_size W h c.upper.idx c.upper.reg (c.index W) c.upper.idx am fm z⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Profiles
end

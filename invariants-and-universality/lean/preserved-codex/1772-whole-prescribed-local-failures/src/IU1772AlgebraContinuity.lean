import IU1772AlgebraHull
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Algebra
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem limit_hull (W : Space N) (um : U ∈ N) (rm : R ∈ N) (xm : X ∈ N)
    (xu : X ⊆ U) (im : i ∈ N) (iu : i ⊆ U) (o : OrdinalSet i)
    (l : LimitIndex i) (p : x ∈ hull N U R X i) :
    ∃ j ∈ i, x ∈ hull N U R X j := by
  have v := ((two xm im).cons rm).cons um
  obtain ⟨Y,ym,m⟩ := select W um v (Test.someIn W (parameter v 3)
    (generatedTest W (parameter v 0).up (parameter v 1).up (parameter v 2).up Slot.new input.up))
  have introY {y j} (ji : j ∈ i) (q : y ∈ hull N U R X j) : y ∈ Y :=
    (m _).mpr ⟨(mem_sep.mp q).1,j,ji,(mem_sep.mp q).2⟩
  have elimY {y} (q : y ∈ Y) : ∃ j ∈ i, y ∈ hull N U R X j := by
    obtain ⟨u,j,k,d⟩ := (m _).mp q
    exact ⟨_,k,mem_sep.mpr ⟨u,d⟩⟩
  have act : Invariant U R Y := by
    intro r rr a h b k z zu e
    obtain ⟨j,jm,u⟩ := elimY h
    obtain ⟨s,sm,w⟩ := elimY k
    rcases o.2.2 _ jm _ sm with d|d|d
    · exact introY sm (hull_closed N U R X s r rr a
        (monotone N U R X (o.2.1 _ sm _ d) u) b w z zu e)
    · subst s
      exact introY jm (hull_closed N U R X j r rr a u b w z zu e)
    exact introY jm (hull_closed N U R X j r rr a u b
      (monotone N U R X (o.2.1 _ jm _ d) w) z zu e)
  obtain ⟨j,ji⟩ := l.1
  refine elimY ((mem_sep.mp p).2 Y ym ⟨fun _ k => introY ji (seed_sub N R _ xu k),act⟩ ?_)
  intro y k
  obtain ⟨s,si,ys⟩ := l.2 _ k
  exact introY si (start_sub N R X (fun _ u => iu (o.1 _ si _ u)) ys)

def traces (N U R X t : ZFSet.{u}) := pairSep (Generated N U R X) t t

theorem traces_mem (W : Space N) (um : U ∈ N) (rm : R ∈ N) (xm : X ∈ N) (tm : t ∈ N) :
    traces N U R X t ∈ N :=
  let v := (two rm xm).cons um
  relation W tm tm v _ (generatedTest W (parameter v 0).up.up (parameter v 1).up.up
    (parameter v 2).up.up Slot.new.up Slot.new)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Algebra
end

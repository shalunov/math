import IU1772ObservationsSelect
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Observations
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem dense_list (W : Space N) (tm : t ∈ N) (P : InternalForcing N) (idx : Indexed N P.carrier)
    (um : U ∈ N) (dense : DenseAt P.carrier P.orderCode U)
    (fm : F ∈ N) (fn : IsFunc t P.carrier F) :
    ∃ v : El t → ZFSet.{u}, Encoded N v ∧ ∀ i, v i ∈ P.carrier ∧ v i ∈ U ∧
      ∃ p : P.Conditions, pair i.val p.val ∈ F ∧ pair (v i) p.val ∈ P.orderCode := by
  let R := pairSep (fun i q => q ∈ U ∧ ∃ p ∈ P.carrier,
    pair i p ∈ F ∧ pair q p ∈ P.orderCode) t P.carrier
  have z := ((two P.carrier_mem P.order_mem).cons fm).cons um
  have rm : R ∈ N := relation W tm P.carrier_mem z _
    ((Test.mem Slot.new (parameter z 0).up.up).and (Test.someIn W (parameter z 2).up.up
        ((Test.edge W Slot.new.up.up Slot.new (parameter z 1).up.up.up).and
          (Test.edge W Slot.new.up Slot.new (parameter z 3).up.up.up))))
  have total (i) (k : i ∈ t) : ∃ q ∈ P.carrier, pair i q ∈ R := by
    obtain ⟨p,l,_⟩ := fn.2 _ k
    have m := (pair_mem_prod.mp (fn.1 l)).2
    obtain ⟨q,b,u,d⟩ := dense _ m
    exact ⟨_,b,rel_pair.mpr ⟨k,b,d,p,m,l,u⟩⟩
  obtain ⟨g,gm,gn,s⟩ := selected_fn W tm idx rm total
  have pick (j : El t) := (gn.2 _ j.property).exists
  choose v y using pick
  refine ⟨v,⟨_,gm,fun i z => ⟨fun l => (gn.2 _ i.property).unique l (y i),
    fun e => e.symm ▸ y i⟩⟩,?_⟩
  intro i
  obtain ⟨_,m,u,p,b,r,w⟩ := rel_pair.mp (s _ _ (y i))
  exact ⟨m,u,⟨_,b⟩,r,w⟩

theorem edge_short (W : Space M) (h : Hyp M D L) (hn : Indexed M n)
    (reg : Regular M n) (hy : Pow M (prod t t) Y)
    (m : pair a b ∈ first M n t Y) : b ∈ Short M n (prod t t) := by
  obtain ⟨_,am,s,bm,g⟩ := (first_iff hy).mp m
  have sub := ((hy.2 _).mp (rel_pair.mp m).2.1).2
  exact short_iff.mpr ⟨sub,bm,small_sub W hn.1 (small_pairs W h hn reg am s) bm g.1⟩

def Echo (p q : ZFSet.{u}) :=
  ∃ r a b f s v c g, p = pair (pair r (pair a b)) f ∧
    q = pair (pair s (pair v c)) g ∧ Mutual a b f v c g

def Matches (P : InternalForcing N) (t U : ZFSet.{u}) :=
  ∀ F ∈ N, IsFunc t P.carrier F →
    ∃ i ∈ t, ∃ j ∈ t, i ∈ j ∧ ∃ p q x y : P.Conditions, pair i p.val ∈ F ∧ pair j q.val ∈ F ∧
      P.le x p ∧ P.le y q ∧ x.val ∈ U ∧ y.val ∈ U ∧ Echo x.val y.val

theorem read_narrow (u : Allocation M N C n t I T) (k : pair p f ∈ C)
    (s : f ⊆ entries I t) : Narrow t f := by
  intro j x z v
  obtain ⟨ji,l⟩ := pair_mem_prod.mp (s v)
  obtain ⟨xt,zt⟩ := pair_mem_prod.mp l
  rcases mem_insert_iff.mp xt with h|h
  · exact .inl h
  obtain ⟨_,_,_,_,w⟩ := u j ji
  exact .inr (w x h z zt ⟨_,k,mark.mpr v⟩).1.1
end MixedBV.Ground.Relative.Native.Signed.Fusion.Observations
end

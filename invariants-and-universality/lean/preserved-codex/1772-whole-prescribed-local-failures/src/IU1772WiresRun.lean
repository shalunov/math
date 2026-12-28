import IU1772WiresDecisions
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Wires
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Advance (C O p R U i f y : ZFSet.{u}) :=
  Through C O p R i f y ∧ ∀ j ∈ i, ∀ x ∈ C, pair j x ∈ f → pair x y ∈ U

theorem advance_defined (W : Space M) {P : InternalForcing M}
    (hi : I ∈ M) (hp : p ∈ P.carrier) (hr : R ∈ M) (hu : U ∈ M) :
    Defined M I P.carrier (Advance P.carrier P.orderCode p R U) := by
  intro X hx
  have v := (((two P.carrier_mem P.order_mem).cons hr).cons (W.down P.carrier_mem hp)).cons hu
  exact relation W (W.prod hi hx) P.carrier_mem v _
    (splitTest W Slot.new.up (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) i f =>
      Advance P.carrier P.orderCode p R U i f w.1)
      (((Test.edge W Slot.new.up.up (parameter v 1).up.up.up.up (parameter v 4).up.up.up.up).and
        ((Test.edge W Slot.new.up Slot.new.up.up (parameter v 2).up.up.up.up).and
          (Test.every W Slot.new.up (Test.every W (parameter v 3).up.up.up.up.up
            ((Test.edge W Slot.new.up Slot.new Slot.new.up.up).imp
              (Test.edge W Slot.new.up.up.up.up Slot.new (parameter v 4).up.up.up.up.up.up)))))).and
      (Test.every W Slot.new.up (Test.every W (parameter v 3).up.up.up.up.up
        ((Test.edge W Slot.new.up Slot.new Slot.new.up.up).imp
          (Test.edge W Slot.new Slot.new.up.up.up.up (parameter v 0).up.up.up.up.up.up))))))

theorem run_seq (W : Space M) {P : InternalForcing M} (hn : n ∈ M) (o : OrdinalSet n)
    (idx : Indexed M P.carrier) (closed : ClosedAt P n) (hi : I ∈ n)
    (um : U ∈ M) (step : ∀ p : P.Conditions, ∃ q, P.le q p ∧
      ∀ r, P.le p r → pair r.val q.val ∈ U) (p : P.Conditions) :
    ∃ v : El I → P.Conditions, Encoded M (fun i => (v i).val) ∧ (∀ i, P.le (v i) p) ∧
      ∀ i j : El I, i.val ∈ j.val → P.le (v j) (v i) ∧ pair (v i).val (v j).val ∈ U := by
  have im := W.down hn hi
  let R := prod I P.carrier
  let F := Advance P.carrier P.orderCode p.val R U
  have k (i : ZFSet.{u}) (l : i ∈ I) (f : ZFSet.{u}) (fm : f ∈ M)
      (g : Governed i P.carrier f F) : ∃ z ∈ P.carrier, F i f z := by
    have a : Governed i P.carrier f (Through P.carrier P.orderCode p.val R) :=
      ⟨g.1,fun j m z u => (g.2 j m z u).1⟩
    obtain ⟨b,bp,h⟩ := lower closed o (o.1 _ hi _ l) p fm a
    obtain ⟨q,qb,e⟩ := step b
    refine ⟨_,q.property,⟨P.trans qb bp,pair_mem_prod.mpr ⟨l,q.property⟩,?_⟩,?_⟩
    · exact fun j m x xm w => P.trans (r := ⟨x,xm⟩) qb (h _ m _ xm w)
    exact fun j m x xm w => e ⟨x,xm⟩ (h _ m _ xm w)
  obtain ⟨f,fm,g⟩ := recursive W im (o.sub hi) idx
    (advance_defined W im p.property (W.prod im idx.1) um) k
  have points (j : El I) : ∃ z : P.Conditions, pair j.val z.val ∈ f := by
    obtain ⟨z,k,_⟩ := g.1.2 _ j.property
    exact ⟨⟨z,(pair_mem_prod.mp (g.1.1 k)).2⟩,k⟩
  choose v h using points
  refine ⟨v,⟨f,fm,fun j _ => ⟨fun k => (g.1.2 _ j.property).unique k (h j),
    fun eq => eq.symm ▸ h j⟩⟩,fun i => (g.2 _ i.property _ (h i)).1.1,?_⟩
  intro i j l
  have m := g.2 _ j.property _ (h j)
  have w := part_pair.mpr ⟨h i,l,(v i).property⟩
  exact ⟨m.1.2.2 _ l _ (v i).property w,m.2 _ l _ (v i).property w⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Wires
end

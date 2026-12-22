module
public import StrictIncidentRanks16
public import Mathlib.Analysis.Convex.Topology
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.FlatSlice16
variable {n h:ℕ} {W:Set (Point n)}

theorem generic_cell (P:Tropical.Cell (WeightCone n)) (H:Rows h n)
    (sur:Function.Surjective (fun v:P.S=>realRows H v.val)):
    P.carrier⊆closure (P.carrier ∩ (realRows H) ⁻¹' genericRates h):=by
  let T:Set P.S:=⋂k,{v|(P.a k) v.val ≤ P.b k}
  let f (v:P.S):WeightCone n:=P.o+v.val
  let K:=((realRows H).comp P.S.subtype).toContinuousLinearMap
  let g (v:P.S):WeightCone h:=realRows H P.o+K v
  have gf (v):realRows H (f v)=g v:=map_add .. 
  have fc:Continuous f:=continuous_const.add continuous_subtype_val
  have good:Dense (g ⁻¹' genericRates h):=(dense_genericRates h).preimage
    ((isOpenMap_add_left (realRows H P.o)).comp (K.isOpenMap sur))
  have tv:Convex ℝ T:=convex_iInter fun k=>convex_halfSpace_le
    (((P.a k).toLinearMap.comp P.S.subtype).isLinear) _
  have op:(interior T).Nonempty:=by
    refine ⟨0,mem_interior_iff_mem_nhds.mpr ?_⟩
    have lt (k):∀ᶠv:P.S in 𝓝 0,(P.a k) v.val<P.b k:=by
      apply (((P.a k).continuous.comp continuous_subtype_val).continuousAt (x:=0)).tendsto.eventually_lt tendsto_const_nhds
      simpa using P.pos k
    filter_upwards [eventually_all.mpr lt] with u au;exact mem_iInter.mpr fun k=>(au k).le
  have inc:T ⊆ closure (interior T ∩ g ⁻¹' genericRates h):=by
    have s:=closure_minimal (good.open_subset_closure_inter (t:=interior T) isOpen_interior) isClosed_closure
    exact subset_closure.trans ((tv.closure_interior_eq_closure_of_nonempty_interior op).symm ▸ s)
  intro z mz
  let v:P.S:=⟨z-P.o,mz.1⟩
  have vt:v∈T:=mem_iInter.mpr mz.2
  have cv:=mem_closure_image (fc.continuousAt (x:=v)) (inc vt)
  have it:f '' (interior T ∩ g ⁻¹' genericRates h)⊆P.carrier∩(realRows H) ⁻¹' genericRates h:=by
    rintro _ ⟨q,⟨qt,qg⟩,rfl⟩
    have e:f q-P.o=q.val:=by dsimp [f];abel
    exact ⟨⟨e ▸ q.property,fun k=>by rw [e];exact mem_iInter.mp (interior_subset qt) k⟩,by change realRows H (f q)∈genericRates h;rw [gf];exact qg⟩
  have fv:f v=z:=by dsimp [v,f];abel
  exact fv ▸ closure_mono it cv

/-- One physical H-slice preserves every H-submersive tropical polyhedron in W,
including all of its lower-rank boundary strata lying in ker H, regardless of
the polyhedral presentation. -/
theorem actual_polyhedral_cuts (hc:ClosedG W) (hi:Irred W) (H:Rows h n)
    (hd:Dominant W (fun p=>monMap H p.2)):
    ∃Z:Set (Point n),∃b:Vec h,ClosedG Z ∧ Irred Z ∧ Z⊆W ∧ (∀p∈Z,monMap H p.2=b) ∧
      ∀P:Tropical.Cell (WeightCone n),P.carrier ⊆ Trop W →
        Function.Surjective (fun v:P.S=>realRows H v.val) →
        P.carrier ∩ ((realRows H).ker:Set (WeightCone n)) ⊆ Trop Z:=by
  apply with_generic hi
  intro K _ _ _ q hq
  obtain ⟨Z,b,cz,iz,sw,fix,eq⟩:=generic_character_fibre hc hq H hd
  refine ⟨Z,b,cz,iz,sw,fix,fun P inc onto w ⟨wc,wk⟩=>?_⟩
  rw [eq];apply boundary_persistence (genericCharacter hc hq) H w wk
  rw [←trop_eq_generic hc hq]
  exact closure_mono (inter_subset_inter_left _ inc) (generic_cell P H onto wc)
end EAC.ResultI.StrictCone.FlatSlice16
end

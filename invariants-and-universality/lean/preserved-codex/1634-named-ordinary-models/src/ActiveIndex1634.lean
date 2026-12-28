import RowSelector1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P R : InternalForcing M} {K X : ZFSet.{u}} {J : Set P.Conditions}

def RowBound (P R : InternalForcing M) (J : Set P.Conditions) :=
  ∀ I X, AtMost M omega I → Ranked M X → CompatibleRow R I X →
    ∃ Y, AtMost M omega Y ∧ Y ⊆ X ∧
      ∀ q ∈ J, ∀ z ∈ X, ActiveRecord M P.orderCode q.val z → z ∈ Y

include B in
theorem active_index (j : Generic P J) (bounds : RowBound P R J) (v : Square M K)
    (u : CompatibleRow R K X) (x : Ranked M X) :
    ∃ A ∈ extension P J, Below (extension P J) A K ∧
      ∀ q ∈ J, ∀ z ∈ X, ActiveRecord M P.orderCode q.val z → z ∈ A := by
  have inc := stock_in_extension P j B.axioms.basic
  have w := generic_space B.axioms j
  have pc := P.carrier_mem
  have rc := R.carrier_mem
  have po := P.order_mem
  let L := relation (prod K X) P.carrier (fun y p =>
    ∃ i ∈ M, ∃ z ∈ M, y = pair i z ∧ (∃ r ∈ M, z = pair i r) ∧ ActiveRecord M P.orderCode p z)
  have lm : L ∈ M := B.rel (B.space.prod v.mem x.1) pc (by unfold ActiveRecord; internal_def)
  obtain ⟨σ,d⟩ := read_set P B.axioms (B.space.prod v.mem x.1) lm
  have dm := reads_mem P (G := J) d
  obtain ⟨Y,⟨ym,T,tm,o,e,em,e'⟩,un,c⟩ := cover_catalog B x
  obtain ⟨F,fm,h,m⟩ := column_choice w (inc x.1) (inc v.mem) (inc B.nat) dm (inc ym)
    (inc tm) o.1.1 ⟨e,inc em,e'⟩ (by
      intro i t
      have im := B.transitive v.mem t
      have sm := singleton_in B.space im
      let W := ZFSet.sep (fun z => ∃ r ∈ M, z = pair i r) X
      have wm : W ∈ M := B.sep x.1 (by internal_def)
      have s : W ⊆ X := fun _ h => (mem_sep.mp h).1
      have a : CompatibleRow R {i} W := by
        refine ⟨?_,fun i r r' p q => u.2 i r r' (s p) (s q)⟩
        intro z b
        obtain ⟨l,_,_,rfl⟩ := mem_sep.mp b
        exact pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,(pair_mem_prod.mp (u.1 l)).2⟩
      obtain ⟨U,b,f,g⟩ := bounds {i} W ⟨sm,B.singleton_bound B.omega_square im⟩
        (Ranked.subset B x wm s) a
      obtain ⟨H,z,r⟩ := c U b (fun _ h => s (f h))
      refine ⟨H,z,?_⟩
      intro y l m
      obtain ⟨_,q,k,p⟩ := (d.2.2 j _).mp m
      obtain ⟨_,_,_,_,_,_,eq,v,a⟩ := rel_mem.mp p
      obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
      exact r _ (g _ k _ (mem_sep.mpr ⟨l,v⟩) a))
  obtain ⟨p,pm,q⟩ := v.mul B v.mem B.nat (B.idBound v.mem) (v.omega_le B)
  obtain ⟨A,l,small,n⟩ := column_index w (inc x.1) (inc v.mem) (inc B.nat) dm (inc ym)
    fm h un m v.inf.1.1 ⟨_,inc pm,q⟩
  refine ⟨_,l,small,?_⟩
  intro q b z k a
  obtain ⟨i,t,r,s,rfl⟩ := mem_prod.mp (u.1 k)
  have e := pair_mem_prod.mpr ⟨t,k⟩
  exact n _ t _ k ((d.2.2 j _).mpr ⟨e,q,b,rel_mem.mpr ⟨e,q.property,_,B.transitive v.mem t,
    _,B.transitive x.1 k,rfl,⟨r,B.transitive rc s,rfl⟩,a⟩⟩)

end IU1634.Internal

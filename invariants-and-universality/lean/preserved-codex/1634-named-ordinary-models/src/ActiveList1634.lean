import TailLaw1634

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

def ActiveLine (P : InternalForcing M) (J : Set P.Conditions) (X i z : ZFSet.{u}) :=
  z ∈ X ∧ (∃ r ∈ M, z = pair i r) ∧ ∃ q ∈ J, ActiveRecord M P.orderCode q.val z

include B in
theorem active_list (j : Generic P J) (bounds : RowBound P R J) (km : K ∈ M)
    (u : CompatibleRow R K X) (x : Ranked M X) :
    ∃ D ∈ extension P J, (∀ i ∈ K, ∀ z, pair i z ∈ D ↔ ActiveLine P J X i z) ∧
      ∃ Y ∈ extension P J, ∃ F ∈ extension P J, IsFunc K Y F ∧
        (∀ A ∈ Y, ∀ z w n, pair z n ∈ A → pair w n ∈ A → z = w) ∧
        ∀ i A, pair i A ∈ F → ∀ z ∈ X, pair i z ∈ D → ∃ n ∈ omega, pair z n ∈ A := by
  have inc := stock_in_extension P j B.axioms.basic
  have w := generic_space B.axioms j
  have pc := P.carrier_mem
  have po := P.order_mem
  let L := relation (prod K X) P.carrier (fun y p =>
    ∃ i ∈ M, ∃ z ∈ M, y = pair i z ∧ (∃ r ∈ M, z = pair i r) ∧ ActiveRecord M P.orderCode p z)
  have lm : L ∈ M := B.rel (B.space.prod km x.1) pc (by unfold ActiveRecord; internal_def)
  obtain ⟨σ,d⟩ := read_set P B.axioms (B.space.prod km x.1) lm
  have dm := reads_mem P (G := J) d
  have read (i) (t : i ∈ K) (z) : pair i z ∈ val P J σ ↔ ActiveLine P J X i z := by
    rw [d.2.2 j]
    constructor
    · rintro ⟨m,q,k,p⟩
      obtain ⟨_,_,_,_,_,_,eq,v,a⟩ := rel_mem.mp p
      obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
      exact ⟨(pair_mem_prod.mp m).2,v,q,k,a⟩
    rintro ⟨s,u,q,k,a⟩
    have e := pair_mem_prod.mpr ⟨t,s⟩
    exact ⟨e,q,k,rel_mem.mpr ⟨e,q.property,_,B.transitive km t,_,B.transitive x.1 s,rfl,u,a⟩⟩
  obtain ⟨Y,⟨ym,T,tm,o,e,em,e'⟩,un,c⟩ := cover_catalog B x
  obtain ⟨F,fm,h,m⟩ := column_choice w (inc x.1) (inc km) (inc B.nat) dm (inc ym)
    (inc tm) o.1.1 ⟨e,inc em,e'⟩ (by
      intro i t
      have im := B.transitive km t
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
      obtain ⟨_,v,q,k,a⟩ := (read i t y).mp m
      exact r _ (g _ k _ (mem_sep.mpr ⟨l,v⟩) a))
  exact ⟨_,dm,read,Y,inc ym,F,fm,h,un,m⟩

end IU1634.Internal

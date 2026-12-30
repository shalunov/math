import IU13BNativeRule5ScopeFamily

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

/-- Every arity space is a subset of the power of its graph product. -/
theorem codes_rank {δ H n X S : V.obj} (d : Inaccessible V δ) (h : levels V δ H)
    (nr : V.mem n (V.app H δ)) (xr : V.mem X (V.app H δ))
    (c : codes V n X S) : V.mem S (V.app H δ) := by
  obtain ⟨P,p⟩ := V.cartesian n X
  apply rank_subset_mem h (rank_power_mem d h (limit_rank_product_object d h nr xr p))
  intro f fs
  have m := (c _).mp fs
  apply (V.laws.power_spec _ _).mpr
  intro t tf
  obtain ⟨i,hi,e⟩ := m.1 _ tf
  exact (p _).mpr ⟨i,_,hi,(m.2 _ hi).1,e⟩

/-- Realize every internal arity, both complete assignment powersets and
the least scoped family below δ. Each pair in that family belongs to
every original closed comparison algebra. -/
theorem elementary_at_of_elementary {δ H U A T j : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H) (tu : V.isTrans U)
    (incl : V.sub (V.app H δ) U) (ar : V.mem A (V.app H δ)) (tr : V.mem T (V.app H δ))
    (e : Elementary V A T j) : ElementaryAt V U V.omega A T j := by
  refine ⟨e.1,?_,?_⟩
  · intro x xa y ya z _ xz yz
    exact e.2.1 _ _ xa ya ((map_at e.1 xz).trans (map_at e.1 yz).symm)
  intro n nw
  have nr := h.trans d.1.1 (at_top _ _) _ (rank_omega_mem d h) _ nw
  obtain ⟨S,s⟩ := V.map_space n A
  obtain ⟨R,r⟩ := V.map_space n T
  have sr := codes_rank d h nr ar s
  have rr := codes_rank d h nr tr r
  have ps := rank_power_mem d h sr
  have pr := rank_power_mem d h rr
  obtain ⟨F,rel,f⟩ := least_scoped_family V U n S R (V.power S) (V.power R)
  obtain ⟨P,p⟩ := V.cartesian (V.power S) (V.power R)
  have fr : V.mem F (V.app H δ) :=
    rank_subset_mem h (limit_rank_product_object d h ps pr p) (fun x hx => (p x).mpr (rel.1 _ hx))
  have su := incl _ sr
  have ru := incl _ rr
  refine ⟨S,su,R,ru,_,incl _ ps,_,incl _ pr,F,incl _ fr,
    fun z _ => s z,fun z _ => r z,fun _ _ => V.laws.power_spec _ _,
    fun _ _ => V.laws.power_spec _ _,f,?_⟩
  intro D dp E ep x xs y yr de xy
  have least (K) (k : Closed V n A T S R K) : V.atPair K D E :=
    (rel.2 _ _ dp ep).mp de K (family_of_closed tu su ru s r k)
  apply e.2.2 _ nw _ _ s r _ _ least _ _ xs yr
  intro i hi
  obtain ⟨a,_,b,_,ia,ib,ab⟩ := xy _ hi
  rw [map_at ((r _).mp yr) ib,map_at ((s _).mp xs) ia,map_at e.1 ab]

end IU13B1.RankClock.Rule5.Scope

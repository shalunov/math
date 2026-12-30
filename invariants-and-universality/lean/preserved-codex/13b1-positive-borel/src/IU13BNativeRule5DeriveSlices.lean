import IU13BNativeRule5DeriveTransfer

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}


/-- A short section is obtained by first pulling back the test, then
looking up a row of E and reading its membership at an encoded seed.
Every auxiliary witness is quantified in the given scope. -/
def ScopedTowerSlice (V : ZFCModel.{0}) (U E n M J Tests Seeds S : V.obj) :=
  ∀ B, V.mem B Tests → ∃ C, V.mem C U ∧ V.atPair M B C ∧
    ∃ p, V.mem p U ∧ p = V.ordered n C ∧
    ∃ T, V.mem T U ∧ V.atPair E p T ∧
    ∃ R, V.mem R U ∧ V.atPair S B R ∧
    ∀ x, V.mem x Seeds → ∃ z, V.mem z U ∧ V.atPair J x z ∧
      (V.mem x R ↔ V.mem z T)

/-- Build the short section as a genuine graph below δ. -/
theorem derive_short_map {δ H X Y j Base Seeds : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H)
    (e : Elementary V X Y j) (inc : V.sub (V.app H δ) X)
    (br : V.mem Base (V.app H δ)) (sr : V.mem Seeds (V.app H δ)) :
    ∃ S, V.mem S (V.app H δ) ∧ V.Map S (V.power Base) (V.power Seeds) ∧
      ∀ B, V.sub B Base → ∀ x,
        V.mem x (V.app S B) ↔ V.mem x Seeds ∧ V.mem x (V.app j B) := by
  obtain ⟨R,r⟩ := V.relate (V.power Base) (V.power Seeds) (push j (V.env Seeds))
    (fun s => ∃ t, V.atPair (s 2) (s 0) t ∧ ∀ x, V.mem x (s 1) ↔ V.mem x (s 3) ∧ V.mem x t)
    (by sets16410)
  change V.Rel (V.power Base) (V.power Seeds) R (fun B C =>
    ∃ t, V.atPair j B t ∧ ∀ x, V.mem x C ↔ V.mem x Seeds ∧ V.mem x t) at r
  obtain ⟨S,m,read⟩ := select r (by
    intro B bp
    have bx := inc _ (rank_subset_mem h br ((V.laws.power_spec _ _).mp bp))
    obtain ⟨C,c⟩ := V.cut Seeds (V.env (V.app j B)) (fun s => V.mem (s 0) (s 1)) (by int16410)
    exact ⟨C,(V.laws.power_spec _ _).mpr (fun _ xc => ((c _).mp xc).1),_,(e.1.2 _ bx).2,c⟩)
  refine ⟨S,rank_map_mem d h (rank_power_mem d h br) (rank_power_mem d h sr) m,m,?_⟩
  intro B bs x
  obtain ⟨t,jt,defn⟩ := read _ ((V.laws.power_spec _ _).mpr bs)
  rw [map_at e.1 jt,defn]

theorem derive_short_slice {δ H Scope j N L Wr I E U n M J Base Seeds : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H) (incl : V.sub (V.app H δ) Scope)
    (nm : V.Map N V.omega Wr) (nw : V.mem n V.omega)
    (tower : ActualDerivedTower V N L j I E U)
    (er : V.mem E (V.app H δ))
    (mr : V.mem M (V.app H δ)) (jr : V.mem J (V.app H δ))
    (m : V.Map M (V.power Base) (V.power (V.app N n))) (js : V.Map J Seeds (V.app L n))
    (read : ∀ B, V.sub B Base → ∀ x, V.mem x Seeds →
      (V.mem (V.app J x) (V.app j (V.app M B)) ↔ V.mem x (V.app j B)))
    {S : V.obj} (sr : V.mem S (V.app H δ)) (s : V.Map S (V.power Base) (V.power Seeds))
    (short : ∀ B, V.sub B Base → ∀ x,
      V.mem x (V.app S B) ↔ V.mem x Seeds ∧ V.mem x (V.app j B)) :
    ScopedTowerSlice V Scope E n M J (V.power Base) Seeds S := by
  have tr := h.trans d.1.1 (at_top _ _)
  have nr := tr _ (rank_omega_mem d h) _ nw
  intro B bp
  obtain ⟨mp,mb⟩ := m.2 _ bp
  have bs := (V.laws.power_spec _ _).mp bp
  have ms := (V.laws.power_spec _ _).mp mp
  have key := (tower.keys (V.ordered n (V.app M B))).mpr ⟨n,_,_,nw,(nm.2 _ nw).2,ms,rfl⟩
  have ee := (tower.map.2 _ key).2
  have cr := derived_edge_mem tr mr mb
  have sb := (s.2 _ bp).2
  refine ⟨_,incl _ cr,mb,_,incl _ (rank_limit_closed_ordered h d.1.1
    (inaccessible_no_last_rank d) nr cr),rfl,_,incl _ (derived_edge_mem tr er ee),ee,
    _,incl _ (derived_edge_mem tr sr sb),sb,?_⟩
  intro x xs
  obtain ⟨jl,je⟩ := js.2 _ xs
  refine ⟨_,incl _ (derived_edge_mem tr jr je),je,?_⟩
  rw [short B bs,tower.read _ nw _ ms,and_iff_right xs,and_iff_right jl,read B bs _ xs]

end IU13B1.RankClock.Rule5

import StemFinite
/-! The domain is the model's entire omega unless the antichain is empty.
Finite nonempty antichains are listed with repetitions allowed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.StemCode
variable {V : ZFCModel.{0}}

variable {D R Q : V.obj}

def Roster (V : ZFCModel.{0}) (D R : V.obj) :=
  (D = V.empty ∧ R = V.empty) ∨ V.Map R V.omega D ∧ V.Onto R V.omega D

theorem roster_exists (h : Count V D) : ∃ R, Roster V D R := by
  by_cases t : ∃ x, V.mem x D
  · obtain ⟨R,p⟩ := onto_of_small h t
    exact ⟨R,.inr p⟩
  · exact ⟨_,.inl ⟨V.laws.ext _ _ (fun x =>
      ⟨fun a => (t ⟨x,a⟩).elim,fun a => (V.laws.empty_spec x a).elim⟩),rfl⟩⟩

theorem Roster.range_eq (h : Roster V D R) (x : V.obj) :
    V.mem x D ↔ ∃ i, V.mem i V.omega ∧ V.atPair R i x := by
  rcases h with ⟨rfl,rfl⟩ | ⟨m,o⟩
  · exact ⟨fun a => (V.laws.empty_spec _ a).elim,by
      rintro ⟨i,_,a⟩
      exact (V.laws.empty_spec _ a).elim⟩
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := o _ hx
    exact ⟨i,hi,(m.2 _ hi).2⟩
  · rintro ⟨i,_,h⟩
    exact (pair_domain m h).2

theorem Roster.unique (h : Roster V D R) {i x y : V.obj}
    (u : V.atPair R i x) (v : V.atPair R i y) : x = y := by
  rcases h with ⟨_,rfl⟩ | ⟨m,_⟩
  · exact (V.laws.empty_spec _ u).elim
  exact (map_at m u).symm.trans (map_at m v)

theorem Roster.pairs (h : Roster V D R) (s : V.sub D Q) :
    V.Rel V.omega Q R (V.atPair R) := by
  refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
  intro z hz
  rcases h with ⟨_,rfl⟩ | ⟨m,_⟩
  · exact (V.laws.empty_spec _ hz).elim
  obtain ⟨i,hi,e⟩ := m.1 _ hz
  exact ⟨_,_,hi,s _ (m.2 _ hi).1,e⟩

theorem successor_roster {G : Set V.obj} (A : Stock V) {N : V.obj} (h : EdgeName A N)
    (g : Generic (first V) G) {D : (Ext g).obj}
    (a : InternalAnti (refresh A g) (g.name N) D) :
    ∃ T j R, ValidStems (refresh A g) T ∧ Count (Ext g) T ∧
      Projection (Ext g) D T j ∧ Count (Ext g) D ∧ Roster (Ext g) D R := by
  obtain ⟨T,j,t,c,p,b⟩ := antichain_count (real_assignment g) (edge_valuation A h g) a
  obtain ⟨R,r⟩ := roster_exists b
  exact ⟨T,j,R,t,c,p,b,r⟩

end IU13B2.Dyadic.StemCode

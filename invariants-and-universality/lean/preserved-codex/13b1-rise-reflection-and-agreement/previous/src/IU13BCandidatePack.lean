import IU13BCandidateTape

namespace IU13B.ModelBT.Wadge.Projective.Candidate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
variable {M : ZFCModel.{0}} {D E F G H I J R S T U A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1500000

theorem pack (p : Pairing M h) (hr : real M r) (mw : M.Map w M.omega M.omega) :
    ∃ a, M.Map a M.omega M.omega ∧ Split M M.omega M.empty h a r w := by
  obtain ⟨D,d⟩ := M.relate M.omega M.omega
    (push h (push M.empty (push r (M.env w))))
    (fun s => ∃ u v, (M.mem (s 0) (s 4) ↔ u = s 3) ∧ M.atPair (s 5) (s 0) v ∧
      Join M (s 2) u v (s 1)) (by unfold Join; int16410)
  change M.Rel M.omega M.omega D (fun i z => ∃ u v, (M.mem i r ↔ u = M.empty) ∧
    M.atPair w i v ∧ Join M h u v z) at d
  obtain ⟨a,ma,s⟩ := select d (fun i hi => by
    have tag : ∃ u, M.mem u M.omega ∧ (M.mem i r ↔ u = M.empty) := by
      by_cases z : M.mem i r
      · exact ⟨_,M.laws.infinity.1.1,iff_of_true z rfl⟩
      exact ⟨_,M.laws.infinity.1.2 _ M.laws.infinity.1.1,iff_of_false z (M.succ_ne _)⟩
    obtain ⟨u,hu,eq⟩ := tag
    obtain ⟨_,q,m,_⟩ := p
    obtain ⟨v,t⟩ := mw.2 _ hi
    have k := m.2 _ ((q _).mpr ⟨_,_,hu,v,rfl⟩)
    exact ⟨_,k.1,u,_,eq,t,_,rfl,k.2⟩)
  refine ⟨a,ma,mw,(M.laws.power_spec _ _).mp hr,?_⟩
  intro i z hi j
  rw [← map_at ma j]
  obtain ⟨u,v,eq,t,q⟩ := s i hi
  refine ⟨eq.trans ⟨fun e => ⟨v,e ▸ q⟩,fun ⟨_,e⟩ => (join_inj p q e).1⟩,?_⟩
  intro b k
  rw [←map_at mw k,map_at mw t]
  exact .inl ⟨_,q⟩

theorem split_unique {r' w'} (p : Pairing M h) (ma : M.Map a M.omega M.omega)
    (s : Split M M.omega M.empty h a r w) (t : Split M M.omega M.empty h a r' w') :
    r = r' ∧ w = w' :=
  ⟨real_ext ((M.laws.power_spec _ _).mpr s.2.1) ((M.laws.power_spec _ _).mpr t.2.1)
    (fun _ hi => (locality p ma ma s t hi rfl).1),
    M.map_ext s.1 t.1 (fun _ hi => (locality p ma ma s t hi rfl).2)⟩

open Columns IU13B.ModelBT.Line.Lz

def Reader (M : ZFCModel.{0}) (D A c f : M.obj) :=
  ∀ r, real M r → (M.mem r D ↔ ∃ w, M.Map w M.omega M.omega ∧
    ∀ n, M.mem n M.omega → Test M A c f M.empty r w n)

theorem reader (top : ∀ P, M.mem P T ↔ CantorOpen M P)
    (c : Generated M (M.power M.omega) T C) (hd : M.mem D C) :
    ∃ A u f, Reader M D A u f := by
  let X := M.power M.omega
  have z : real M M.empty := (M.laws.power_spec _ _).mpr (fun _ v => (M.laws.empty_spec _ v).elim)
  obtain ⟨A,q⟩ := M.relate X X (M.env D) (fun s => M.mem (s 1) (s 2)) (by int16410)
  change M.Rel X X A (fun _ v => M.mem v D) at q
  have sec : Sections M X C A := by
    intro x hx
    refine ⟨D,hd,fun y => ?_⟩
    exact ⟨fun u => ⟨c.sigma.sets _ hd _ u,(q.2 _ _ hx (c.sigma.sets _ hd _ u)).mpr u⟩,
      fun u => (q.2 _ _ hx u.1).mp u.2⟩
  have only (y) (u : M.mem y (M.singleton M.empty)) : y = M.empty :=
    ((M.laws.pair_spec _ _ _).mp u).elim id id
  obtain ⟨K,e,v,f,s⟩ := make_index top c sec (small_one only) (fun _ u => (only _ u).symm ▸ z)
    ⟨M.empty,(M.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
  refine ⟨A,v,f,fun r hr => (q.2 _ _ z hr).symm.trans ⟨tested s hr,?_⟩⟩
  rintro ⟨w,m,t⟩
  have j := M.laws.infinity.1.1
  rw [←only _ (s.rows.2 _ j).1] at t ⊢
  exact certified s top j hr m t

end IU13B.ModelBT.Wadge.Projective.Candidate

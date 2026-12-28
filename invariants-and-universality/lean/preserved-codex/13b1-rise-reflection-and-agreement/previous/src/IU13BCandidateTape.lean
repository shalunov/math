import IU13BCandidateTruth

namespace IU13B.ModelBT.Wadge.Projective.Candidate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
variable {M : ZFCModel.{0}} {D E F G H I J R S T U A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1500000

/-! Pair each bit of the diagram with one natural from a witness for
the Borel part. Decode unused digits too, so that testing a prefix
never requires testing the validity of the rest of a tape. -/
def Join (M : ZFCModel.{0}) (h i j z : M.obj) :=
  ∃ u, u = M.ordered i j ∧ M.atPair h u z

def Second (M : ZFCModel.{0}) (h e z j : M.obj) :=
  (∃ i, Join M h i j z) ∨ (j = e ∧ ¬∃ i k, Join M h i k z)

def Split (M : ZFCModel.{0}) (o e h a r w : M.obj) :=
  M.Map w o o ∧ M.sub r o ∧
  ∀ n z, M.mem n o → M.atPair a n z →
    (M.mem n r ↔ ∃ j, Join M h e j z) ∧ ∀ j, M.atPair w n j → Second M h e z j

theorem dSplit (M : ZFCModel.{0}) (o e h a r w : Nat) :
    M.D (fun s => Split M (s o) (s e) (s h) (s a) (s r) (s w)) := by
  unfold Split Second Join
  sets16410

theorem join_inj {i' j'} (p : Pairing M h) (u : Join M h i j z)
    (v : Join M h i' j' z) : i = i' ∧ j = j' := by
  obtain ⟨_,_,m,t⟩ := p
  obtain ⟨_,rfl,w⟩ := u
  obtain ⟨_,rfl,y⟩ := v
  exact ordered_inj (M := M)
    (t _ _ (pair_domain m w).1 (pair_domain m y).1 ((map_at m w).trans (map_at m y).symm))

theorem join_second (p : Pairing M h) (u : Join M h i j z)
    (v : Second M h e z k) : j = k :=
  v.elim (fun ⟨_,t⟩ => (join_inj p u t).2) (fun t => (t.2 ⟨_,_,u⟩).elim)

theorem same_second (p : Pairing M h) (u : Second M h e z j)
    (v : Second M h e z k) : j = k := by
  rcases u with ⟨_,w⟩|u
  · exact join_second p w v
  rcases v with ⟨i,w⟩|v
  · exact (u.2 ⟨i,k,w⟩).elim
  exact u.1.trans v.1.symm

theorem split (p : Pairing M h) (ma : M.Map a M.omega M.omega) :
    ∃ r w, Split M M.omega M.empty h a r w := by
  obtain ⟨r,t⟩ := M.cut M.omega (push a (push M.empty (M.env h)))
    (fun s => ∃ z j, M.atPair (s 1) (s 0) z ∧ Join M (s 3) (s 2) j z)
    (by unfold Join; int16410)
  change ∀ n, M.mem n r ↔ M.mem n M.omega ∧ ∃ z j, M.atPair a n z ∧ Join M h M.empty j z at t
  obtain ⟨R,d⟩ := M.relate M.omega M.omega (push a (push h (M.env M.empty)))
    (fun s => ∃ z, M.atPair (s 2) (s 0) z ∧ Second M (s 3) (s 4) z (s 1))
    (by unfold Second Join; int16410)
  change M.Rel M.omega M.omega R (fun n j => ∃ z, M.atPair a n z ∧ Second M h M.empty z j) at d
  obtain ⟨w,m,l⟩ := select d (fun n hn => by
    by_cases e : ∃ i j, Join M h i j (M.app a n)
    · obtain ⟨i,j,u⟩ := e
      obtain ⟨_,q,mh,_⟩ := p
      obtain ⟨_,rfl,v⟩ := u
      obtain ⟨_,_,_,hj,k⟩ := (q _).mp (pair_domain mh v).1
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) k
      exact ⟨_,hj,_,(ma.2 _ hn).2,.inl ⟨_,_,rfl,v⟩⟩
    exact ⟨_,M.laws.infinity.1.1,_,(ma.2 _ hn).2,.inr ⟨rfl,e⟩⟩)
  refine ⟨r,w,m,fun _ v => ((t _).mp v).1,?_⟩
  intro n z hn b
  rw [←map_at ma b]
  constructor
  · rw [t,and_iff_right hn]
    exact ⟨fun ⟨_,j,v,u⟩ => ⟨j,by rwa [map_at ma v]⟩,fun ⟨j,u⟩ => ⟨_,j,(ma.2 _ hn).2,u⟩⟩
  intro j u
  obtain ⟨_,v,k⟩ := l _ hn
  rwa [map_at ma v,←map_at m u]

theorem locality {a' r' w'} (p : Pairing M h) (ma : M.Map a M.omega M.omega)
    (mb : M.Map a' M.omega M.omega) (s : Split M M.omega M.empty h a r w)
    (t : Split M M.omega M.empty h a' r' w') (hi : M.mem i M.omega)
    (l : M.app a i = M.app a' i) : (M.mem i r ↔ M.mem i r') ∧ M.app w i = M.app w' i := by
  have u := s.2.2 i _ hi (ma.2 _ hi).2
  have v := t.2.2 i _ hi (mb.2 _ hi).2
  rw [l] at u
  exact ⟨u.1.trans v.1.symm,same_second p (u.2 _ (s.1.2 _ hi).2) (v.2 _ (t.1.2 _ hi).2)⟩

end IU13B.ModelBT.Wadge.Projective.Candidate

import IU13BSuccessorDense

namespace IU13B.ModelBT.Wadge.Rank.Successor
open IU16410 IU16410.ZFCModel IU11121.Forcing Line.Lz Line.Dyad
open IU13B2.Dyadic IU13B1.Large
variable {M E : ZFCModel.{0}} {P V T X p q x y i j A B α β : M.obj} {G : Set M.obj}
set_option maxHeartbeats 1600000

theorem fixed_tapes (M : ZFCModel.{0}) (x : M.obj) :
    Eventually M M.omega x ↔ Eventual M M.omega x := by
  constructor
  · rintro ⟨n,hn,k⟩
    have h := M.laws.infinity.1.2 _ hn
    have a : M.mem n (M.succ n) := (M.mem_succ _ _).mpr (.inr rfl)
    refine ⟨_,h,?_⟩
    intro i hi q
    have t : M.mem n i := by
      rcases M.omega_ord.2.2 _ _ hn hi with e|e|e
      · exact (q ((M.mem_succ _ _).mpr (.inr e.symm))).elim
      · exact e
      exact (q ((M.mem_succ _ _).mpr (.inl e))).elim
    rcases k with k|k
    · exact iff_of_true (k _ hi t) (k _ h a)
    exact iff_of_false (k _ hi t) (k _ h a)
  rintro ⟨n,hn,k⟩
  have d (i) (hi : M.mem i M.omega) (v : M.mem n i) : M.mem i x ↔ M.mem n x :=
    k i hi fun l => not_self M _ (M.omega_ord.2.1 _ hi _ v _ l)
  refine ⟨n,hn,?_⟩
  by_cases w : M.mem n x
  · exact .inl fun _ h t => (d _ h t).mpr w
  exact .inr fun _ h t u => w ((d _ h t).mp u)

theorem fixed_value (h : Valid M p) (v : M.atPair p x y)
    (z : Eventually M M.omega x) : y = M.empty :=
  h.2.1 x y _ v (h.2.2.2 _ (inputs h v).1 ((fixed_tapes M _).mp z))

def Wanted (M : ZFCModel.{0}) (I β P p : M.obj) :=
  ∃ i x y, M.mem i I ∧ ¬M.mem i β ∧ Entry M P i x y ∧ M.atPair p x y

theorem dWanted (M : ZFCModel.{0}) (I β P p : ℕ) :
    M.D (fun s => Wanted M (s I) (s β) (s P) (s p)) := by
  unfold Wanted
  repeat first | apply ZFCModel.D.some | apply ZFCModel.D.both | apply ZFCModel.D.neg |
    apply ZFCModel.D.atom | apply entry_code | apply ZFCModel.D.atPair

theorem generic_hits (a : Prescriptions M P) (g : Generic (IU13B2.Dyadic.first M) G)
    (b : M.mem β M.omegaOne) :
    ∃ i x y, M.mem i M.omegaOne ∧ ¬M.mem i β ∧ Entry M P i x y ∧
      ¬Eventually M M.omega x ∧ ∃ p ∈ G, M.atPair p x y := by
  obtain ⟨D,d⟩ := M.cut (pres M).carrier (push M.omegaOne (push β (M.env P)))
    (fun s => Wanted M (s 1) (s 2) (s 3) (s 0)) (by apply dWanted)
  change ∀ p, M.mem p D ↔ M.mem p (pres M).carrier ∧ Wanted M M.omegaOne β P p at d
  obtain ⟨p,hp,v⟩ := meet_set g (d := D) (fun p hp => by
    obtain ⟨q,r,t⟩ := prescribe a hp b
    exact ⟨q,r,(d _).mpr ⟨((pres M).valid q).mpr r.1,t⟩⟩)
  obtain ⟨_,i,x,y,h,k,u,r⟩ := (d _).mp v
  exact ⟨i,x,y,h,k,u,a.free i x y u,p,hp,r⟩

end IU13B.ModelBT.Wadge.Rank.Successor

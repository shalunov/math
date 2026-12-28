import IU13BCorrectionRead

namespace IU13B.ModelBT.Wadge.Projective.Columns
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
variable {M : ZFCModel.{0}}
  {A D H K T B P R S W U V X Y F t c f e a b x y i j k m n p q u v z : M.obj}
set_option maxHeartbeats 900000

def Tail (M : ZFCModel.{0}) (o p a : M.obj) :=
  M.Map a o o ∧ ∀ i, M.mem i o → ∃ j v, j = M.succ i ∧ M.atPair p j v ∧ M.atPair a i v

theorem dTail (M : ZFCModel.{0}) (o p a : ℕ) :
    M.D (fun s => Tail M (s o) (s p) (s a)) := by
  unfold Tail
  sets16410

theorem Tail.eq (t : Tail M M.omega p a) (mp : M.Map p M.omega M.omega)
    (hi : M.mem i M.omega) : M.app a i = M.app p (M.succ i) := by
  obtain ⟨_,_,rfl,g,h⟩ := t.2 i hi
  exact (map_at t.1 h).trans (map_at mp g).symm

theorem Tail.unique (t : Tail M M.omega p a) (s : Tail M M.omega p q)
    (mp : M.Map p M.omega M.omega) : a = q :=
  M.map_ext t.1 s.1 (fun _ h => (t.eq mp h).trans (s.eq mp h).symm)

theorem tail (mp : M.Map p M.omega M.omega) : ∃ a, Tail M M.omega p a := by
  obtain ⟨R,t⟩ := M.relate M.omega M.omega (M.env p)
    (fun s => ∃ i, i = M.succ (s 0) ∧ M.atPair (s 2) i (s 1)) (by sets16410)
  obtain ⟨a,m,q⟩ := select t (fun i hi =>
    ⟨_,(mp.2 _ (M.laws.infinity.1.2 i hi)).1,_,rfl,(mp.2 _ (M.laws.infinity.1.2 i hi)).2⟩)
  change ∀ i, M.mem i M.omega → ∃ j, j = M.succ i ∧ M.atPair p j (M.app a i) at q
  refine ⟨a,m,fun i hi => ?_⟩
  obtain ⟨j,e,v⟩ := q _ hi
  exact ⟨j,_,e,v,(m.2 _ hi).2⟩

theorem cons (ma : M.Map a M.omega M.omega) (hk : M.mem k M.omega) :
    ∃ p, M.Map p M.omega M.omega ∧ M.app p M.empty = k ∧ Tail M M.omega p a := by
  obtain ⟨R,r⟩ := M.relate M.omega M.omega (push M.empty (push k (M.env a)))
    (fun s => (s 0 = s 2 ∧ s 1 = s 3) ∨ ∃ i, s 0 = M.succ i ∧ M.atPair (s 4) i (s 1))
    (by sets16410)
  change M.Rel M.omega M.omega R (fun j y =>
    (j = M.empty ∧ y = k) ∨ ∃ i, j = M.succ i ∧ M.atPair a i y) at r
  obtain ⟨p,m,s⟩ := select r (fun j hj => by
    rcases M.pred j hj with h|⟨i,v,l⟩
    · exact ⟨k,hk,.inl ⟨h,rfl⟩⟩
    exact ⟨_,(ma.2 _ v).1,.inr ⟨i,l,(ma.2 _ v).2⟩⟩)
  refine ⟨p,m,?_,ma,?_⟩
  · rcases s _ M.laws.infinity.1.1 with h|⟨i,e,_⟩
    · exact h.2
    exact (M.succ_ne i e.symm).elim
  intro i hi
  have w := M.laws.infinity.1.2 _ hi
  obtain ⟨j,d,t⟩ := (s _ w).resolve_left (fun v => M.succ_ne _ v.1)
  obtain rfl := M.succ_inj hi (pair_domain ma t).1 d
  exact ⟨_,_,rfl,(m.2 _ w).2,t⟩

def Choice (M : ZFCModel.{0}) (o z A R c f e x y a b v n : M.obj) :=
  (v = z ∧ (∃ w, M.atPair e n w ∧ x ≠ w) ∧ matrix M R x y a b) ∨
  ∃ j w, M.mem j o ∧ v = M.succ j ∧ M.atPair e j w ∧ same M n w x ∧ Test M A c f w y a n

def Switch (M : ZFCModel.{0}) (o z A R c f e x y p b : M.obj) :=
  ∃ a v n, Tail M o p a ∧ M.atPair p z v ∧ M.atPair b z n ∧
    Choice M o z A R c f e x y a b v n

theorem dSwitch (M : ZFCModel.{0}) (o z A R c f e x y p b : ℕ) :
    M.D (fun s => Switch M (s o) (s z) (s A) (s R) (s c) (s f) (s e)
      (s x) (s y) (s p) (s b)) := by
  unfold Switch Choice same
  repeat first | apply dTail | apply dMatrix | apply dTest | apply D.atPair | apply D.succEq |
    apply D.atom | apply D.equal | apply D.both | apply D.iff | apply D.neg | apply D.either |
    apply D.imp | apply D.every | apply D.some

theorem switch_iff (mp : M.Map p M.omega M.omega) (mb : M.Map b M.omega M.omega)
    (t : Tail M M.omega p a) : Switch M M.omega M.empty A R c f e x y p b ↔
      Choice M M.omega M.empty A R c f e x y a b (M.app p M.empty) (M.app b M.empty) := by
  constructor
  · rintro ⟨q,v,n,h,u,w,g⟩
    rwa [t.unique h mp,map_at mp u,map_at mb w]
  exact fun u => ⟨_,_,_,t,(mp.2 _ M.laws.infinity.1.1).2,(mb.2 _ M.laws.infinity.1.1).2,u⟩

end IU13B.ModelBT.Wadge.Projective.Columns

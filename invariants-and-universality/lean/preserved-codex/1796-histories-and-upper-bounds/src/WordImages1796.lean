import GuestTransfer1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (D E : GroupCode M) {A B f W n v s a l x : M.obj}

theorem push_word (j : Hom D E f)
    (inv : ∀ z, M.mem z D.carrier → M.app f (D.inverse z) = E.inverse (M.app f z))
    (hn : M.mem n M.omega) (hv : M.Map v n M.omega) (ha : M.Map a M.omega D.carrier)
    (hl : M.Map l n D.carrier) (letD : Letters M D.inv n v s a l) (val : WordValue D l n x)
    (ma : M.Map A M.omega E.carrier)
    (eq : ∀ i, M.mem i M.omega → M.app A i = M.app f (M.app a i)) :
    ∃ L, M.Map L n E.carrier ∧ Letters M E.inv n v s A L ∧ WordValue E L n (M.app f x) := by
  obtain ⟨L,m,b⟩ := post hl j.1
  obtain ⟨p,u,y⟩ := val
  obtain ⟨q,k,c⟩ := post u.map j.1
  refine ⟨L,m,(letter_iff E hv ma m).mpr ?_,q,⟨k,?_,?_⟩,?_⟩
  · intro i hi
    have d := (letter_iff D hv ha hl).mp letD i hi
    rw [b _ hi,eq _ (hv.2 _ hi).1]
    exact ⟨fun h => (congrArg (M.app f) (d.1 h)).trans (inv _ (ha.2 _ (hv.2 _ hi).1).1),
      fun h => congrArg (M.app f) (d.2 h)⟩
  · have z : M.mem M.empty (M.succ n) := by
      rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 hn with rfl|t|t
      · exact (M.mem_succ _ _).mpr (.inr rfl)
      · exact (M.mem_succ _ _).mpr (.inl t)
      · exact (M.laws.empty_spec _ t).elim
    exact (c _ z).trans ((congrArg (M.app f) u.start).trans j.2.1)
  · intro i hi
    have r : M.mem i (M.succ n) := (M.mem_succ _ _).mpr (.inl hi)
    have t : M.mem (M.succ i) (M.succ n) := by
      have si := M.laws.infinity.1.2 _ (M.omega_ord.1 _ hn _ hi)
      rcases M.omega_ord.2.2 _ _ si hn with e|e|e
      · exact (M.mem_succ _ _).mpr (.inr e)
      · exact (M.mem_succ _ _).mpr (.inl e)
      · rcases (M.mem_succ _ _).mp e with k'|k'
        · exact (not_self M _ (M.omega_ord.2.1 _ hn _ hi _ k')).elim
        · exact (not_self M _ (k' ▸ hi)).elim
    rw [c _ t,c _ r,b _ hi,u.step _ hi]
    exact j.2.2 _ _ (u.map.2 _ r).1 (hl.2 _ hi).1
  · have i := (pair_domain u.map y).1
    have z := (c _ i).trans (congrArg (M.app f) (map_at u.map y))
    exact z ▸ (k.2 _ i).2

theorem Separation.words {d : M.obj} (h : Separation D E d f) (w : Satisfies D W) :
    Satisfies E W := by
  intro n v s p hn hv hs a l x ma ml t val
  have aa := widen ma h.reps.sub
  obtain ⟨k,y,m,b,u⟩ := eval_exists D hn hv s aa
  have id := w _ _ _ p hn hv hs a k y aa m b u
  obtain ⟨L,mL,e,q⟩ := push_word D E h.hom h.inv hn hv aa m b u ma
    (fun _ hi => (h.reps.fixed _ (ma.2 _ hi).1).symm)
  have eq : l = L := by
    apply map_unique ml mL
    intro i hi
    have c := (letter_iff E hv ma ml).mp t _ hi
    have d' := (letter_iff E hv ma mL).mp e _ hi
    by_cases neg : M.mem i s
    · exact (c.1 neg).trans (d'.1 neg).symm
    · exact (c.2 neg).trans (d'.2 neg).symm
  subst L
  obtain ⟨z,_,unique⟩ := word_value_unique E hn ml
  exact (unique x val).trans ((unique _ q).symm.trans ((congrArg (M.app f) id).trans h.hom.2.1))

theorem Separation.abelian {d : M.obj} (h : Separation D E d f) (a : Abelian D) :
    Abelian E := by
  intro x y hx hy
  obtain ⟨u,hu,rfl⟩ := h.onto D E _ hx
  obtain ⟨v,hv,rfl⟩ := h.onto D E _ hy
  rw [← h.hom.2.2 _ _ hu hv,← h.hom.2.2 _ _ hv hu,a _ _ hu hv]

end IU1796.History

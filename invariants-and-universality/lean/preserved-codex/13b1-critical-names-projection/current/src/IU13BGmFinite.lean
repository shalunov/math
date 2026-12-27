import IU13BGmMoves
import OrdinalFacts16410

/-! Generate the four finite tapes by induction in the membership model. -/
namespace IU13B.ModelBT.Wadge
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}
variable {S H U V i n m x e u v x' e' u' v' : M.obj}

theorem sub_succ (o : M.Ordinal n) (p : M.mem i n) : M.sub (M.succ i) n := by
  intro j h
  exact ((M.mem_succ _ _).mp h).elim (o.1 _ p _) (fun e => e.symm ▸ p)

theorem transfer (o : M.Ordinal n) (h : run M S H U V n x e u v)
    (a : agree M n x e u v x' e' u' v') : run M S H U V n x' e' u' v' := by
  intro i hi
  obtain ⟨p,q,r,s⟩ := a
  have t := o.1 _ hi
  have l := p.restrict (sub_succ o hi)
  have move (W) := playBit_congr W l (q.restrict t) (r.restrict t) (s.restrict t)
  obtain ⟨f,_,rfl,g,j,k⟩ := h _ hi
  exact ⟨(p _ hi).symm.trans (f.trans
    (playBit_congr S (p.restrict t) (q.restrict t) (r.restrict t) (s.restrict t))),
    _,rfl,(q _ hi).symm.trans (g.trans (move H)),(r _ hi).symm.trans (j.trans (move U)),
    (s _ hi).symm.trans (k.trans (move V))⟩

theorem append (M : ZFCModel.{u}) (n x : M.obj) (p : Prop) :
    ∃ y, same M n x y ∧ (M.mem n y ↔ p) := by
  obtain ⟨a,t⟩ := M.cut n (M.env x) (fun s => M.mem (s 0) (s 1)) (by int16410)
  change ∀ j, M.mem j a ↔ M.mem j n ∧ M.mem j x at t
  rcases Classical.em p with v|v
  · let y := M.sUnion (M.pair a (M.singleton n))
    have r (i) : M.mem i y ↔ M.mem i a ∨ i = n := by
      unfold y
      rw [M.laws.union_spec]
      constructor
      · rintro ⟨b,h,g⟩
        rcases (M.laws.pair_spec _ _ _).mp h with l|l <;> subst b
        · exact .inl g
        · exact .inr (((M.laws.pair_spec _ _ _).mp g).elim id id)
      · rintro (k|k)
        · exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),k⟩
        · exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),
            (M.laws.pair_spec _ _ _).mpr (.inl k)⟩
    refine ⟨y,?_,⟨fun _ => v,fun _ => (r n).mpr (.inr rfl)⟩⟩
    intro i hi
    rw [r,t]
    exact ⟨fun k => .inl ⟨hi,k⟩,fun h =>
      (h.resolve_right (fun l => not_self M n (l ▸ hi))).2⟩
  · exact ⟨a,fun i h => ⟨fun k => (t i).mpr ⟨h,k⟩,fun k => ((t i).mp k).2⟩,
      ⟨fun k => (not_self M n ((t n).mp k).1).elim,fun k => (v k).elim⟩⟩

theorem extend_run (o : M.Ordinal n) (t : run M S H U V n x e u v) :
    ∃ a b c d, run M S H U V (M.succ n) a b c d := by
  obtain ⟨a,p,f⟩ := append M n x (playBit M S n n x e u v)
  obtain ⟨b,q,g⟩ := append M n e (playBit M H n (M.succ n) a e u v)
  obtain ⟨c,r,j⟩ := append M n u (playBit M U n (M.succ n) a e u v)
  obtain ⟨d,s,k⟩ := append M n v (playBit M V n (M.succ n) a e u v)
  refine ⟨a,b,c,d,?_⟩
  intro i hi
  rcases (M.mem_succ _ _).mp hi with h|h
  · exact transfer o t ⟨p,q,r,s⟩ i h
  · subst i
    have idn : same M (M.succ n) a a := fun _ _ => Iff.rfl
    exact ⟨f.trans (playBit_congr S p q r s),_,rfl,g.trans (playBit_congr H idn q r s),
      j.trans (playBit_congr U idn q r s),k.trans (playBit_congr V idn q r s)⟩

theorem finite_run (M : ZFCModel.{u}) (S H U V : M.obj) :
    ∀ n, M.mem n M.omega → ∃ x e u v, run M S H U V n x e u v := by
  refine M.induct (push S (push H (push U (M.env V))))
    (fun s => ∃ x e u v, run M (s 1) (s 2) (s 3) (s 4) (s 0) x e u v)
    (by repeat first | apply D.some | apply run_def) ?_ ?_
  · exact ⟨M.empty,M.empty,M.empty,M.empty,fun i h => (M.laws.empty_spec i h).elim⟩
  · intro n hn l
    obtain ⟨x,e,u,v,t⟩ := l
    exact extend_run (ord_mem M.omega_ord hn) t

end IU13B.ModelBT.Wadge

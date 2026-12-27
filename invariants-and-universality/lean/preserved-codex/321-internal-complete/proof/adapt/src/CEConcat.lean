import CEWitness
import IU311InternalPrefixTable
open IU16410 IU823FO Classical
noncomputable section
namespace CE321.Bridge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

variable {w v w' v' e : M.obj} {n m : N M}

def catVal (n : N M) (w v i : M.obj) :=
  if M.mem i n.v then read M w i else read M v (offset n (asN M i)).v
def cat (n m : N M) (w v : M.obj) := graph M (plus n m).v (catVal n w v)
theorem valDef (n : N M) (w v : M.obj) : V (base M) (catVal n w v) := by
  unfold catVal; repeat' first | pstep | with_reducible apply IU311Internal.numOffset
theorem natMem (n : N M) (hx : M.mem x n.v) : ∃ i : N M, i < n ∧ i.v = x :=
  ⟨⟨_,IU311Internal.bounded_nat n _ hx⟩,hx,rfl⟩
theorem leftMem (m : N M) (hx : M.mem x n.v) : M.mem x (plus n m).v := by
  obtain ⟨i,h,rfl⟩ := natMem n hx
  exact tll h (leP _ _)
theorem rightMem (n : N M) {i : N M} (h : i < m) : M.mem (plus n i).v (plus n m).v := strictR n h
theorem cat_left (m : N M) (w v : M.obj) (h : M.mem x n.v) :
    read M (cat n m w v) x = read M w x := by
  rw [cat,read_graph (valDef _ _ _) (leftMem m h),catVal,ite_eq_left h]
theorem cat_right (n : N M) (w v : M.obj) {i : N M} (h : i < m) :
    read M (cat n m w v) (plus n i).v = read M v i.v := by
  have no : ¬ M.mem (plus n i).v n.v := nlt (leP _ _)
  rw [cat,read_graph (valDef _ _ _) (rightMem n h),catVal,ite_eq_right no,asN_v,offset_eq]
theorem splitMem (n m : N M) (h : M.mem x (plus n m).v) :
    M.mem x n.v ∨ ∃ i : N M, i < m ∧ x = (plus n i).v := by
  obtain ⟨i,hi,rfl⟩ := natMem _ h
  rcases split_sum n m i hi with a|⟨j,e,rfl⟩
  · exact .inl a
  exact .inr ⟨j,e,rfl⟩
theorem cat_tuple (p : Tuple M n.v w) (q : Tuple M m.v v) : Tuple M (plus n m).v (cat n m w v) := by
  refine ⟨graph_canon _ (valDef _ _ _),?_⟩
  intro i hi
  rcases splitMem _ _ hi with a|⟨j,b,rfl⟩
  · rw [cat_left _ _ _ a]; exact p.2 _ a
  rw [cat_right _ _ _ b]; exact q.2 _ b

theorem cat_inj (p : Distinct M n.v w) (q : Distinct M m.v v)
    (cross : ∀ i j, M.mem i n.v → M.mem j m.v → read M w i ≠ read M v j) :
    Distinct M (plus n m).v (cat n m w v) := by
  intro i j hi hj e
  rcases splitMem _ _ hi with a|⟨r,b,rfl⟩ <;> rcases splitMem _ _ hj with c|⟨s,d,rfl⟩
  · rw [cat_left _ _ _ a,cat_left _ _ _ c] at e; exact p _ _ a c e
  · rw [cat_left _ _ _ a,cat_right _ _ _ d] at e; exact (cross _ _ a d e).elim
  · rw [cat_right _ _ _ b,cat_left _ _ _ c] at e; exact (cross _ _ c b e.symm).elim
  rw [cat_right _ _ _ b,cat_right _ _ _ d] at e
  rw [N.ext (q _ _ b d e)]

theorem cat_lift (n m : N M) (e w v : M.obj) :
    liftTuple M e (plus n m).v (cat n m w v) =
    cat n m (liftTuple M e n.v w) (liftTuple M e m.v v) := by
  refine IU311Internal.On.ext (f:=liftTuple M e (plus n m).v (cat n m w v))
    (g:=cat n m (liftTuple M e n.v w) (liftTuple M e m.v v))
    (on_graph _ (by pf)) (on_graph _ (valDef _ _ _)) ?_
  intro i hi
  rw [lift_read _ _ _ hi]
  rcases splitMem _ _ hi with a|⟨j,b,rfl⟩
  · rw [cat_left _ _ _ a,cat_left _ _ _ a,lift_read _ _ _ a]
  rw [cat_right _ _ _ b,cat_right _ _ _ b,lift_read _ _ _ (show M.mem j.v m.v from b)]

def SplitCol (n m : N M) (z a b : M.obj) :=
  M.sub z (plus n m).v ∧ M.sub a n.v ∧ M.sub b m.v ∧
  (∀ i, M.mem i n.v → (M.mem i z ↔ M.mem i a)) ∧
  (∀ j : N M, j < m → (M.mem (plus n j).v z ↔ M.mem j.v b))
theorem SplitCol.nil (n m : N M) : SplitCol n m M.empty M.empty M.empty :=
  ⟨emsub _,emsub _,emsub _,fun _ _ => Iff.rfl,fun _ _ => iff_of_false (M.empty_spec _) (M.empty_spec _)⟩
theorem SplitCol.trace (n m : N M) (w v d : M.obj) :
    SplitCol n m (trc M (plus n m).v (cat n m w v) d) (trc M n.v w d) (trc M m.v v d) := by
  refine ⟨trc_sub _ _ _,trc_sub _ _ _,trc_sub _ _ _,?_,?_⟩
  · intro i hi
    rw [trc_at,trc_at,cat_left _ _ _ hi,and_iff_right hi,and_iff_right (leftMem m hi)]
  intro j hj
  rw [trc_at,trc_at,cat_right _ _ _ hj,and_iff_right (rightMem n hj),
    and_iff_right (show M.mem j.v m.v from hj)]
theorem SplitCol.unique (s : SplitCol n m z a b) (t : SplitCol n m z x y) : a = x ∧ b = y := by
  constructor
  · apply M.ext; intro i
    by_cases h : M.mem i n.v
    · exact (s.2.2.2.1 _ h).symm.trans (t.2.2.2.1 _ h)
    exact iff_of_false (fun e => h (s.2.1 _ e)) (fun e => h (t.2.1 _ e))
  apply M.ext; intro i
  by_cases h : M.mem i m.v
  · obtain ⟨j,hj,rfl⟩ := natMem _ h
    exact (s.2.2.2.2 _ hj).symm.trans (t.2.2.2.2 _ hj)
  exact iff_of_false (fun e => h (s.2.2.1 _ e)) (fun e => h (t.2.2.1 _ e))
theorem SplitCol.whole (s : SplitCol n m z a b) (t : SplitCol n m x a b) : z = x := by
  apply M.ext; intro i
  by_cases h : M.mem i (plus n m).v
  · rcases splitMem _ _ h with u|⟨j,v,rfl⟩
    · exact (s.2.2.2.1 _ u).trans (t.2.2.2.1 _ u).symm
    exact (s.2.2.2.2 _ v).trans (t.2.2.2.2 _ v).symm
  exact iff_of_false (fun e => h (s.1 _ e)) (fun e => h (t.1 _ e))
theorem pair_to_col (h : M.atPair (joint M n.v m.v w v) a b) :
    ∃ z, IU311Internal.Shape M (plus n m).v (cat n m w v) z ∧ SplitCol n m z a b := by
  rcases (pairTrace _ _ _ _ _ _).mp h with ⟨rfl,rfl⟩|⟨d,s,t,rfl,rfl⟩
  · exact ⟨_,.inl rfl,SplitCol.nil _ _⟩
  exact ⟨_,.inr ⟨_,(small_iff _).mpr s,t,trc_at _ _ _⟩,SplitCol.trace _ _ _ _ _⟩
theorem col_to_pair (h : IU311Internal.Shape M (plus n m).v (cat n m w v) z) :
    ∃ a b, M.atPair (joint M n.v m.v w v) a b ∧ SplitCol n m z a b := by
  rcases h with rfl|⟨d,s,t,k⟩
  · exact ⟨_,_,(in_joint _ _ _ _).1,SplitCol.nil _ _⟩
  rw [(trc_uni _ _ _ _).mp k]
  exact ⟨_,_,(pairTrace _ _ _ _ _ _).mpr (.inr ⟨_,(small_iff _).mp s,t,rfl,rfl⟩),SplitCol.trace _ _ _ _ _⟩
theorem cat_equal (n m : N M) (w v w' v' : M.obj) :
    IU311Internal.EqualShape M (plus n m).v (cat n m w v) (cat n m w' v') ↔
    joint M n.v m.v w v = joint M n.v m.v w' v' := by
  constructor
  · intro h
    have conv {r s p q : M.obj} (k : IU311Internal.EqualShape M (plus n m).v (cat n m r s) (cat n m p q))
        {a b} (e : M.atPair (joint M n.v m.v r s) a b) : M.atPair (joint M n.v m.v p q) a b := by
      obtain ⟨z,hz,t⟩ := pair_to_col e
      obtain ⟨x,y,eq,g⟩ := col_to_pair ((k z).mp hz)
      obtain ⟨rfl,rfl⟩ := t.unique g
      exact eq
    exact subeq ((joint_link n m w v).mono (fun _ _ => conv h))
      ((joint_link n m w' v').mono (fun _ _ => conv (fun z => (h z).symm)))
  intro h
  have conv {r s p q : M.obj} (k : joint M n.v m.v r s = joint M n.v m.v p q)
      {z} (e : IU311Internal.Shape M (plus n m).v (cat n m r s) z) :
      IU311Internal.Shape M (plus n m).v (cat n m p q) z := by
    obtain ⟨a,b,t,u⟩ := col_to_pair e
    rw [k] at t
    obtain ⟨x,g,h⟩ := pair_to_col t
    rwa [u.whole h]
  exact fun _ => ⟨conv h,conv h.symm⟩

end CE321.Bridge

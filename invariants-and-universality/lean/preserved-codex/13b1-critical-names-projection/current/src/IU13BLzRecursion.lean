import IU13BLzStates

/-! Internal recursion and internal induction give a coherent pair of
descending sequences along the whole omega of the model. -/
namespace IU13B.ModelBT.Line.Lz
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {X b K J f u e A B i j C D : M.obj}

def PairAt (M : ZFCModel.{u}) (u i A B : M.obj) : Prop :=
  ∃ z, M.atPair u i z ∧ Row M z i A B

theorem def_pairAt (M : ZFCModel.{u}) (u i A B : Nat) :
    M.D (fun a => PairAt M (a u) (a i) (a A) (a B)) := by
  unfold PairAt
  apply D.some
  apply D.both
  · apply D.atPair
  · apply def_row

structure Run (M : ZFCModel.{u}) (X b e u J : M.obj) : Prop where
  table : M.Map u M.omega J
  carrier : ∀ z, M.mem z J ↔ State M M.omega X b z
  next : ∀ i, M.mem i M.omega → NextRow M e (M.app u i) (M.app u (M.succ i))

theorem pair_unique (h : Run M X b e u J) (p : PairAt M u i A B) (q : PairAt M u i C D) :
    A = C ∧ B = D := by
  obtain ⟨z,m,r⟩ := p
  obtain ⟨w,n,s⟩ := q
  have eq := (map_at h.table m).symm.trans (map_at h.table n)
  subst w
  exact (rows_unique r s).2

theorem pair_info (h : Run M X b e u J) (p : PairAt M u i A B) :
    M.mem i M.omega ∧ M.sub A X ∧ M.sub B X ∧ ¬Apart M b A B := by
  obtain ⟨z,m,r⟩ := p
  obtain ⟨n,S,T,w,a⟩ := (h.carrier _).mp (pair_domain h.table m).2
  obtain ⟨rfl,rfl,rfl⟩ := rows_unique r w
  exact a

theorem pair_step (h : Run M X b e u J) (p : PairAt M u i A B) :
    ∃ C D c, PairAt M u (M.succ i) C D ∧ M.sub C A ∧ M.sub D B ∧ M.atPair e i c ∧
      (∃ V, M.mem V c ∧ M.sub C V) ∧ ∃ W, M.mem W c ∧ M.sub D W := by
  have m := (pair_info h p).1
  obtain ⟨z,y,t⟩ := p
  obtain ⟨n,R,S,j,U,V,c,a,d,g,k,p',q',v⟩ := h.next i m
  rw [map_at h.table y] at a
  obtain ⟨rfl,rfl,rfl⟩ := rows_unique t a
  subst j
  exact ⟨U,V,c,⟨_,(h.table.2 _ (M.laws.infinity.1.2 _ m)).2,d⟩,p',q',k,v⟩

theorem total_pairs (h : Run M X b e u J) (p : PairAt M u M.empty A B) :
    ∀ n, M.mem n M.omega → ∃ C D, PairAt M u n C D := by
  refine M.induct (M.env u) (fun s => ∃ C D, PairAt M (s 1) (s 0) C D)
    (by apply D.some; apply D.some; apply def_pairAt) ⟨A,B,p⟩ ?_
  rintro n _ ⟨C,D,t⟩
  change PairAt M u n C D at t
  obtain ⟨U,V,_,z,_⟩ := pair_step h t
  exact ⟨U,V,z⟩

theorem nested (h : Run M X b e u J) (p : PairAt M u M.empty A B) :
    ∀ j, M.mem j M.omega → ∀ i U V S T, M.mem i j → PairAt M u i U V →
      PairAt M u j S T → M.sub S U ∧ M.sub T V := by
  refine M.induct (M.env u) (fun a => ∀ i U V S T, M.mem i (a 0) →
    PairAt M (a 1) i U V → PairAt M (a 1) (a 0) S T → M.sub S U ∧ M.sub T V)
    (by repeat first | apply def_pairAt | apply D.every | apply D.atom |
          apply D.imp | apply D.both | apply D.sub) ?_ ?_
  · exact fun i _ _ _ _ m => (M.laws.empty_spec i m).elim
  · intro j hj ih i U V S T a z y
    change PairAt M u i U V at z
    change PairAt M u (M.succ j) S T at y
    obtain ⟨E,F,w⟩ := total_pairs h p _ hj
    obtain ⟨P,Q,_,l,r,s,_⟩ := pair_step h w
    obtain ⟨rfl,rfl⟩ := pair_unique h l y
    rcases (M.mem_succ j i).mp a with t|rfl
    · have x := ih _ _ _ _ _ t z w
      exact ⟨fun _ m => x.1 _ (r _ m),fun _ m => x.2 _ (s _ m)⟩
    · obtain ⟨rfl,rfl⟩ := pair_unique h z w
      exact ⟨r,s⟩

theorem compare (h : Run M X b e u J) {U V : M.obj} (p : PairAt M u M.empty U V)
    (q : PairAt M u i A B) (r : PairAt M u j C D) :
    (M.sub C A ∧ M.sub D B) ∨ (M.sub A C ∧ M.sub B D) := by
  have m := (pair_info h q).1
  have n := (pair_info h r).1
  rcases M.omega_ord.2.2 i j m n with rfl|k|k
  · obtain ⟨rfl,rfl⟩ := pair_unique h q r
    exact .inl ⟨fun _ a => a,fun _ a => a⟩
  · exact .inl (nested h p j n i _ _ _ _ k q r)
  · exact .inr (nested h p i m j _ _ _ _ k r q)

theorem make_run (s : SigmaOn M X b) (a : M.sub A X) (d : M.sub B X)
    (k : ¬Apart M b A B) (v : Book M M.omega X K) (m : M.Map e M.omega K) :
    ∃ J u, Run M X b e u J ∧ PairAt M u M.empty A B := by
  obtain ⟨I,l⟩ := states (M := M) X b
  obtain ⟨g,h,p⟩ := successor s v m l
  let y := M.ordered M.empty (M.ordered A B)
  have w : M.mem y I := (l _).mpr ⟨_,_,_,⟨_,rfl,rfl⟩,M.laws.infinity.1.1,a,d,k⟩
  obtain ⟨z,t,r⟩ := M.iterate h w
  refine ⟨I,z,⟨t,l,fun i hi => ?_⟩,y,r.1,_,rfl,rfl⟩
  rw [M.run_eval h t r i hi]
  exact p _ (t.2 _ hi).1

end IU13B.ModelBT.Line.Lz

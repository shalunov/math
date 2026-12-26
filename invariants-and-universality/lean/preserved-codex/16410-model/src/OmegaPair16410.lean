import Iteration16410

/-! A pairing injection for the model's own naturals, including any
nonstandard ones. Even codes are roots, odd codes are unique successors. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel
universe u
variable (M : ZFCModel.{u})

theorem split_omega :
    ∃ d o, M.Map d M.omega M.omega ∧ M.Map o M.omega M.omega ∧
      M.InjOn d M.omega ∧ M.InjOn o M.omega ∧
      ∀ n m, M.mem n M.omega → M.mem m M.omega → M.app d n ≠ M.app o m := by
  have zero := M.laws.infinity.1.1
  have succ := M.laws.infinity.1.2
  obtain ⟨f,hf⟩ := M.relate M.omega M.omega (M.env M.empty)
    (fun s => ∃ j, j = M.succ (s 0) ∧ s 1 = M.succ j) (by sets16410)
  obtain ⟨v,hv,he⟩ := select hf (fun n hn =>
    ⟨_,succ _ (succ _ hn),_,rfl,rfl⟩)
  have ve (x) (hx : M.mem x M.omega) : M.app v x = M.succ (M.succ x) := by
    obtain ⟨_,rfl,e⟩ := he x hx
    exact e
  obtain ⟨d,hd,hr⟩ := M.iterate hv zero
  have dz := map_at hd hr.1
  have shift (n) (hn : M.mem n M.omega) : M.app d (M.succ n) = M.succ (M.succ (M.app d n)) :=
    (M.run_eval hv hd hr n hn).trans (ve _ (hd.2 _ hn).1)
  obtain ⟨s,hs⟩ := M.relate M.omega M.omega (M.env d)
    (fun z => ∃ y, M.atPair (z 2) (z 0) y ∧ z 1 = M.succ y) (by sets16410)
  obtain ⟨o,ho,hop⟩ := select hs (fun x hx =>
    ⟨_,succ _ (hd.2 x hx).1,_,(hd.2 _ hx).2,rfl⟩)
  have oe (x) (hx : M.mem x M.omega) : M.app o x = M.succ (M.app d x) := by
    obtain ⟨y,p,q⟩ := hop x hx
    exact q.trans (congrArg M.succ (map_at hd p).symm)
  let good (n : M.obj) := ∀ m a b, M.atPair d n a → M.atPair d m b →
    (a = b → n = m) ∧ ¬a = M.succ b
  have hall : ∀ n, M.mem n M.omega → good n := by
    refine M.induct (M.env d) (fun s => ∀ m a b, M.atPair (s 1) (s 0) a →
      M.atPair (s 1) m b → (a = b → s 0 = m) ∧ ¬a = M.succ b) (by sets16410) ?_ ?_
    · change good M.empty
      intro m a b p q
      rw [← map_at hd p,dz]
      refine ⟨?_,(M.succ_ne b).symm⟩
      intro e
      rcases M.pred m (pair_domain hd q).1 with t|⟨z,hz,rfl⟩
      · exact t.symm
      · exact (M.succ_ne _ ((shift z hz).symm.trans ((map_at hd q).trans e.symm))).elim
    · intro n hn ih
      change good n at ih
      change good (M.succ n)
      intro m a b p q
      rw [← map_at hd p, shift n hn,← map_at hd q]
      have dn := (hd.2 _ hn).1
      rcases M.pred m (pair_domain hd q).1 with t|⟨z,hz,rfl⟩
      · rw [t,dz]
        exact ⟨fun e => (M.succ_ne _ e).elim,fun e => M.succ_ne _
          (M.succ_inj (succ _ dn) zero e)⟩
      · rw [shift z hz]
        have dz' := (hd.2 _ hz).1
        have a := ih z _ _ (hd.2 _ hn).2 (hd.2 _ hz).2
        exact ⟨fun e => congrArg M.succ (a.1 (M.succ_inj dn dz'
          (M.succ_inj (succ _ dn) (succ _ dz') e))),
          fun e => a.2 (M.succ_inj dn (succ _ dz')
            (M.succ_inj (succ _ dn) (succ _ (succ _ dz')) e))⟩
  have inj : M.InjOn d M.omega :=
    fun x y hx hy => (hall x hx y _ _ (hd.2 _ hx).2 (hd.2 _ hy).2).1
  refine ⟨d,o,hd,ho,inj,?_,?_⟩
  · intro x y hx hy e
    rw [oe x hx,oe y hy] at e
    exact inj _ _ hx hy (M.succ_inj (hd.2 _ hx).1 (hd.2 _ hy).1 e)
  · intro n m hn hm
    rw [oe m hm]
    exact (hall n hn m _ _ (hd.2 _ hn).2 (hd.2 _ hm).2).2


def chain (o d z n u w : M.obj) : Prop :=
  M.Map u w w ∧ ∃ a, M.atPair d n a ∧ M.atPair u z a ∧
    ∀ k x y m, M.atPair u k x → M.atPair o x y → m = M.succ k → M.atPair u m y

theorem D.chain (o d z n u w : Nat) :
    M.D (fun s => M.chain (s o) (s d) (s z) (s n) (s u) (s w)) := by
  unfold ZFCModel.chain
  sets16410

theorem omega_square {A : M.obj} (hA : M.Product M.omega M.omega A) :
    M.AtMost A M.omega := by
  obtain ⟨d,o,hd,ho,inj,ioj,disj⟩ := M.split_omega
  let C := fun i u => M.chain o d M.empty i u M.omega
  have init {i u : M.obj} (h : C i u) : M.app u M.empty = M.app d i := by
    obtain ⟨hu,a,p,q,_⟩ := h
    exact (map_at hu q).trans (map_at hd p).symm
  have step {i u n : M.obj} (h : C i u) (hn : M.mem n M.omega) :
      M.app u (M.succ n) = M.app o (M.app u n) := by
    obtain ⟨hu,a,_,q,r⟩ := h
    exact M.run_eval ho hu ⟨q,r⟩ _ hn
  let good (n : M.obj) := ∀ i u j v m y, C i u → C j v →
    M.atPair u n y → M.atPair v m y → i = j ∧ n = m
  have ht : ∀ n, M.mem n M.omega → good n := by
    refine M.induct (push o (push d (push M.empty (M.env M.omega))))
      (fun s => ∀ i u j v m y, M.chain (s 1) (s 2) (s 3) i u (s 4) →
        M.chain (s 1) (s 2) (s 3) j v (s 4) →
        M.atPair u (s 0) y → M.atPair v m y → i = j ∧ s 0 = m)
      (by repeat first | apply D.chain | apply D.atPair | apply D.equal | apply D.both |
                         apply D.imp | apply D.every) ?_ ?_
    · change good M.empty
      intro i u j v m y hi hj p q
      have a := (pair_domain hd hi.2.choose_spec.1).1
      have b := (pair_domain hd hj.2.choose_spec.1).1
      have e := (map_at hi.1 p).trans (map_at hj.1 q).symm
      rw [init hi] at e
      rcases M.pred _ (pair_domain hj.1 q).1 with t|⟨z,hz,rfl⟩
      · rw [t,init hj] at e
        exact ⟨inj _ _ a b e,t.symm⟩
      · exact (disj _ _ a (hj.1.2 _ hz).1 (e.trans (step hj hz))).elim
    · intro n hn ih
      change good n at ih
      change good (M.succ n)
      intro i u j v m y hi hj p q
      have e := (map_at hi.1 p).trans (map_at hj.1 q).symm
      rw [step hi hn] at e
      rcases M.pred _ (pair_domain hj.1 q).1 with t|⟨z,hz,rfl⟩
      · rw [t,init hj] at e
        exact (disj _ _ (pair_domain hd hj.2.choose_spec.1).1 (hi.1.2 _ hn).1 e.symm).elim
      · rw [step hj hz] at e
        have eq := ioj _ _ (hi.1.2 _ hn).1 (hj.1.2 _ hz).1 e
        have pair := ih _ _ _ _ _ _ hi hj (hi.1.2 _ hn).2 (eq.symm ▸ (hj.1.2 _ hz).2)
        exact ⟨pair.1,congrArg M.succ pair.2⟩
  obtain ⟨r,hr⟩ := M.relate A M.omega (push o (push d (push M.empty (M.env M.omega))))
    (fun s => ∃ i n u, s 0 = M.ordered i n ∧
      M.chain (s 2) (s 3) (s 4) i u (s 5) ∧ M.atPair u n (s 1))
    (by repeat first | apply D.chain | apply D.orderedEq | apply D.atPair |
                       apply D.both | apply D.some)
  change M.Rel A M.omega r (fun a y => ∃ i n u, a = M.ordered i n ∧ C i u ∧ M.atPair u n y) at hr
  apply disjoint_codes hr
  · intro a ha
    obtain ⟨i,n,hi,hn,rfl⟩ := (hA a).mp ha
    obtain ⟨u,hu,h⟩ := M.iterate ho (hd.2 _ hi).1
    exact ⟨_,(hu.2 _ hn).1,i,n,u,rfl,⟨hu,_,(hd.2 _ hi).2,h⟩,(hu.2 _ hn).2⟩
  · rintro _ _ y _ _ _ ⟨i,n,u,rfl,hi,p⟩ ⟨j,m,v,rfl,hj,q⟩
    obtain ⟨rfl,rfl⟩ := ht _ (pair_domain hi.1 p).1 _ _ _ _ _ _ hi hj p q
    rfl

end IU16410.ZFCModel

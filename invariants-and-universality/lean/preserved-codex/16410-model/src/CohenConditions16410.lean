import CountableFamilies16410

/-! The actual partial functions in the public CohenModel. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {a x p i n b : M.obj}

theorem finite_adjoin (ha : FiniteSet M a) (hn : ¬ M.mem x a) :
    FiniteSet M (M.adjoin a x) := by
  obtain ⟨m,hm,f,hf,inj,onto⟩ := ha
  obtain ⟨r,hr⟩ := M.relate (M.adjoin a x) (M.succ m) (push f (push x (M.env m)))
    (fun s => M.atPair (s 2) (s 0) (s 1) ∨ (s 0 = s 3 ∧ s 1 = s 4)) (by sets16410)
  change M.Rel (M.adjoin a x) (M.succ m) r (fun z y => M.atPair f z y ∨ (z = x ∧ y = m)) at hr
  obtain ⟨g,hg,e⟩ := select hr fun z hz => by
    rcases (M.adjoin_iff _ _ _).mp hz with u|u
    · exact ⟨_,(M.mem_succ _ _).mpr (.inl (hf.2 _ u).1),.inl (hf.2 _ u).2⟩
    · exact ⟨_,(M.mem_succ _ _).mpr (.inr rfl),.inr ⟨u,rfl⟩⟩
  have new : M.app g x = m :=
    (e _ ((M.adjoin_iff _ _ _).mpr (.inr rfl))).elim
      (fun h => (hn (pair_domain hf h).1).elim) And.right
  have old (z) (hz : M.mem z a) : M.app f z = M.app g z :=
    (e _ ((M.adjoin_iff _ _ _).mpr (.inl hz))).elim
      (map_at hf) fun h => (hn (h.1 ▸ hz)).elim
  refine ⟨_,M.laws.infinity.1.2 _ hm,g,hg,?_,?_⟩
  · intro y z hy hz t
    rcases (M.adjoin_iff _ _ _).mp hy with u|rfl <;> rcases (M.adjoin_iff _ _ _).mp hz with v|rfl
    · exact inj _ _ u v ((old _ u).trans (t.trans (old _ v).symm))
    · exact (not_self M m (((old _ u).trans (t.trans new)) ▸ (hf.2 _ u).1)).elim
    · exact (not_self M m (((old _ v).trans (t.symm.trans new)) ▸ (hf.2 _ v).1)).elim
    · rfl
  · intro y hy
    rcases (M.mem_succ _ _).mp hy with u|rfl
    · obtain ⟨z,hz,rfl⟩ := onto y u
      exact ⟨_,(M.adjoin_iff _ _ _).mpr (.inl hz),(old _ hz).symm⟩
    · exact ⟨_,(M.adjoin_iff _ _ _).mpr (.inr rfl),new⟩

def put (M : ZFCModel.{u}) (p i n b : M.obj) :=
  M.adjoin p (M.ordered (M.ordered i n) b)

theorem put_bit {j m c : M.obj} :
    M.bit (M.put p i n b) j m c ↔ M.bit p j m c ∨ (j = i ∧ m = n ∧ c = b) := by
  unfold put Sets.bit Sets.atPair
  rw [M.adjoin_iff]
  apply or_congr Iff.rfl
  constructor
  · intro e
    obtain ⟨eq,t⟩ := ordered_inj (M := M) e
    obtain ⟨u,v⟩ := ordered_inj (M := M) eq
    exact ⟨u,v,t⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

theorem extend_condition (hp : M.AddCondition p) (hi : M.mem i M.K) (hn : M.mem n M.omega)
    (hb : M.mem b M.two) (free : ∀ c, ¬M.bit p i n c) : M.AddCondition (M.put p i n b) := by
  refine ⟨finite_adjoin hp.1 (free b),?_,?_⟩
  · intro t ht
    rcases (M.adjoin_iff _ _ _).mp ht with e|e
    · exact hp.2.1 _ e
    · exact ⟨_,_,_,hi,hn,hb,e⟩
  · intro j m c d u v
    rcases put_bit.mp u with t|⟨rfl,rfl,rfl⟩
    · rcases put_bit.mp v with l|⟨rfl,rfl,rfl⟩
      · exact hp.2.2 _ _ _ _ t l
      · exact (free _ t).elim
    · exact (put_bit.mp v).elim (fun l => (free _ l).elim) fun e => e.2.2.symm

theorem free_row (hp : M.AddCondition p) :
    ∃ n, M.mem n M.omega ∧ ∀ i b, ¬M.bit p i n b := by
  obtain ⟨a,ha,e⟩ := hp.1
  apply Classical.byContradiction
  intro no
  apply smaller M.omega_card ha
  refine trans ?_ (small_of_equinum e)
  obtain ⟨r,hr⟩ := M.relate M.omega p (M.env p)
    (fun s => ∃ y i b, s 1 = M.ordered y b ∧ y = M.ordered i (s 0)) (by sets16410)
  change M.Rel M.omega p r (fun n t => ∃ y i b, t = M.ordered y b ∧ y = M.ordered i n) at hr
  apply disjoint_codes hr
  · intro n hn
    have hit : ∃ i b, M.bit p i n b := Classical.byContradiction fun neg =>
      no ⟨n,hn,fun i b v => neg ⟨i,b,v⟩⟩
    obtain ⟨i,b,v⟩ := hit
    exact ⟨_,v,_,i,b,rfl,rfl⟩
  · rintro n m _ _ _ _ ⟨_,i,b,rfl,rfl⟩ ⟨_,j,c,t,rfl⟩
    exact (ordered_inj (M := M) (ordered_inj (M := M) t).1).2

theorem poset (M : ZFCModel.{u}) :
    ∃ P, ∀ p, M.mem p P ↔ M.AddCondition p := by
  obtain ⟨C,hC⟩ := M.cartesian M.K M.omega
  obtain ⟨B,hB⟩ := M.cartesian C M.two
  obtain ⟨P,hP⟩ := M.cut (M.power B) (push M.omega (push M.K (M.env M.two)))
    (fun s => (∃ n, M.mem n (s 1) ∧ M.Equinum (s 0) n) ∧
      (∀ t, M.mem t (s 0) → ∃ i n b z, M.mem i (s 2) ∧ M.mem n (s 1) ∧ M.mem b (s 3) ∧
        z = M.ordered i n ∧ t = M.ordered z b) ∧
      (∀ z b c, M.atPair (s 0) z b → M.atPair (s 0) z c → b = c)) (by sets16410)
  refine ⟨P,?_⟩
  intro p
  constructor
  · intro h
    obtain ⟨_,f,t,u⟩ := (hP p).mp h
    refine ⟨f,?_,fun _ _ _ _ => u _ _ _⟩
    intro y hy
    obtain ⟨i,n,b,z,hi,hn,hb,rfl,e⟩ := t y hy
    exact ⟨_,_,_,hi,hn,hb,e⟩
  · intro h
    apply (hP p).mpr
    refine ⟨(M.laws.power_spec _ _).mpr ?_,h.1,?_,?_⟩
    · intro y hy
      obtain ⟨i,n,b,hi,hn,hb,e⟩ := h.2.1 y hy
      exact (hB _).mpr ⟨_,_,(hC _).mpr ⟨i,n,hi,hn,rfl⟩,hb,e⟩
    · intro y hy
      obtain ⟨i,n,b,hi,hn,hb,e⟩ := h.2.1 y hy
      exact ⟨i,n,b,_,hi,hn,hb,rfl,e⟩
    · intro z b c u v
      obtain ⟨i,n,d,_,_,_,eq⟩ := h.2.1 _ u
      have e : z = M.ordered i n := (ordered_inj (M := M) eq).1
      subst z
      exact h.2.2 _ _ _ _ u v

end IU16410.ZFCModel

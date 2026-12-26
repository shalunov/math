import Transport621
open IU16410
namespace IU621
universe u
variable {M : Sets.{u}} {P x y n f g A B R T U : M.obj}

structure Window (M : Sets.{u}) (P f : M.obj) : Prop where
  copy : ContinuousCopy M P f
  op : ∀ x n, M.mem x (Cantor M) → M.mem n M.omega →
    ∃ m, M.mem m M.omega ∧ ∀ a, M.mem a P → Near M (M.app f x) m a →
      ∃ v, M.mem v (Cantor M) ∧ Near M x n v ∧ M.app f v = a

theorem ZF.window (h : ZF M) (pp : Perfect M P) (hx : M.mem x P) (hn : M.mem n M.omega) :
    ∃ f, Window M P f ∧ ∀ z, M.mem z (Cantor M) → Near M x n (M.app f z) := by
  obtain ⟨A,e⟩ := h.sep P (P := Near M x n)
    (fun C _ ha => nearDef M C _ _ _ (C.const _) (C.const _) ha)
  have sub : M.sub A P := fun _ ha => ((e _).mp ha).1
  have pa : Perfect M A := by
    refine ⟨fun _ ha => pp.1 _ (sub _ ha),⟨x,(e _).mpr ⟨hx,nearSelf _ _ _⟩⟩,?_,?_⟩
    · intro y hy dense
      obtain ⟨z,hz,yz⟩ := dense _ hn
      refine (e _).mpr ⟨pp.2.2.1 _ hy ?_,((e _).mp hz).2.chain yz.rev⟩
      intro i hi
      obtain ⟨a,ha,ya⟩ := dense _ hi
      exact ⟨a,sub _ ha,ya⟩
    · intro y hy i hi
      obtain ⟨m,hm,nm,im⟩ := h.upper hn hi
      obtain ⟨z,hz,yz,ne⟩ := pp.2.2.2 _ (sub _ hy) _ hm
      exact ⟨z,(e _).mpr ⟨hz,((e _).mp hy).2.chain (yz.cut nm)⟩,yz.cut im,ne⟩
  obtain ⟨f,u,_⟩ := h.perfectHomeo pa
  have near (z) (hz : M.mem z (Cantor M)) := ((e _).mp (u.map.2 _ hz).1).2
  have mf : M.Map f (Cantor M) P :=
    ⟨u.map.1,fun _ hz => ⟨sub _ (u.map.2 _ hz).1,(u.map.2 _ hz).2⟩⟩
  refine ⟨f,⟨⟨mf,u.inj,fun _ _ hz hi => ⟨_,hi,fun _ hv => u.forward _ _ _ hz hv hi⟩⟩,?_⟩,near⟩
  intro z i hz hi
  obtain ⟨l,hl,back⟩ := u.backward _ _ hz hi
  obtain ⟨m,hm,nm,lm⟩ := h.upper hn hl
  refine ⟨m,hm,?_⟩
  intro a ha za
  obtain ⟨v,hv,rfl⟩ := u.onto a ((e _).mpr ⟨ha,(near _ hz).chain (za.cut nm)⟩)
  exact ⟨v,hv,back _ hv (za.cut lm),rfl⟩

theorem ZF.offZero (h : ZF M) :
    ∃ f, ContinuousCopy M (Cantor M) f ∧
      ∀ x, M.mem x (Cantor M) → M.empty ≠ M.app f x := by
  have real : M.mem M.omega (Cantor M) := (h.power _ _).mpr (fun _ e => e)
  obtain ⟨f,w,near⟩ := h.window h.perfect real (h.next h.zero)
  refine ⟨f,w.copy,?_⟩
  intro x hx e
  have t := (near x hx M.empty (h.succMem.mpr (.inr rfl))).mp h.zero
  exact h.empty _ (e ▸ t : M.mem M.empty M.empty)

theorem ContinuousCopy.after (c : ContinuousCopy M P f) (h : ZF M)
    (d : ContinuousCopy M (Cantor M) g) :
    ∃ j, ContinuousCopy M P j ∧ ∀ x, M.mem x (Cantor M) → M.app j x = M.app f (M.app g x) := by
  obtain ⟨j,mj,ev⟩ := h.comp d.1 c.1
  refine ⟨j,⟨mj,?_,?_⟩,ev⟩
  · intro x y hx hy e
    rw [ev _ hx,ev _ hy] at e
    exact d.2.1 _ _ hx hy (c.2.1 _ _ (d.1.2 _ hx).1 (d.1.2 _ hy).1 e)
  · intro x n hx hn
    obtain ⟨k,hk,b⟩ := c.2.2 _ _ (d.1.2 _ hx).1 hn
    obtain ⟨m,hm,a⟩ := d.2.2 _ _ hx hk
    refine ⟨m,hm,?_⟩
    intro y hy xy
    rw [ev _ hx,ev _ hy]
    exact b _ (d.1.2 _ hy).1 (a _ hy xy)

theorem Window.pullTest (u : Window M P f) (v : Window M P g)
    (h : ZF M) (thin : Nowhere M P R) :
    ∀ x y n, M.mem x (Cantor M) → M.mem y (Cantor M) → M.mem n M.omega →
    ∃ a b m, M.mem a (Cantor M) ∧ M.mem b (Cantor M) ∧ M.mem m M.omega ∧
      M.sub n m ∧ Near M x n a ∧ Near M y n b ∧
      ∀ c d, M.mem c (Cantor M) → M.mem d (Cantor M) → Near M a m c → Near M b m d →
        ¬ M.atPair R (M.app f c) (M.app g d) := by
  intro x y n hx hy hn
  obtain ⟨k,hk,j⟩ := u.op _ _ hx hn
  obtain ⟨l,hl,p⟩ := v.op _ _ hy hn
  obtain ⟨r,hr,kr,lr⟩ := h.upper hk hl
  obtain ⟨c,d,t,hc,hd,ht,_,xc,yd,no⟩ := thin _ _ _ (u.copy.1.2 _ hx).1 (v.copy.1.2 _ hy).1 hr
  obtain ⟨a,ha,xa,rfl⟩ := j _ hc (xc.cut kr)
  obtain ⟨b,hb,yb,rfl⟩ := p _ hd (yd.cut lr)
  obtain ⟨i,hi,ac⟩ := u.copy.2.2 _ _ ha ht
  obtain ⟨s,hs,bd⟩ := v.copy.2.2 _ _ hb ht
  obtain ⟨q,hq,iq,sq⟩ := h.upper hi hs
  obtain ⟨m,hm,nm,qm⟩ := h.upper hn hq
  exact ⟨a,b,m,ha,hb,hm,nm,xa,yb,fun _ _ hz hw az bw =>
    no _ _ (u.copy.1.2 _ hz).1 (v.copy.1.2 _ hw).1
      (ac _ hz ((az.cut qm).cut iq)) (bd _ hw ((bw.cut qm).cut sq))⟩

end IU621

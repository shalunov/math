import ReadPanels

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

variable {W R T X : V}

def Tree (X : V) := ∀ j c, M.App X j c ↔ h.Follows j c

theorem node_nat (e : h.Node j n y) : M.E j M.N := by
  obtain ⟨_,_,_,_,_,a,_⟩ := e
  exact ((h.pairTable_spec _ _ _).mp a).2.2.1

theorem node_tree : ∃ X, h.Tree X := by
  obtain ⟨Y,ey⟩ := h.node_table
  obtain ⟨X,_,ex⟩ := h.graph M.N M.N
    (fun j c => ∃ n y, M.App Y j (M.op n y) ∧ M.App Y c (M.op (M.succ n) y)) (by zf_form)
  refine ⟨X,?_⟩
  intro j c
  constructor
  · intro e
    obtain ⟨_,_,n,y,a,b⟩ := (ex _ _).mp e
    exact ⟨n,y,(ey _ _ _).mp a,(ey _ _ _).mp b⟩
  · rintro ⟨n,y,a,b⟩
    exact (ex _ _).mpr ⟨h.node_nat a,h.node_nat b,n,y,(ey _ _ _).mpr a,(ey _ _ _).mpr b⟩

def Windows (W : V) := ∀ j, M.E j M.N → ∃ n, M.E n M.N ∧
  ∀ x y, M.E x h.tape → M.E y h.tape → M.Same n x y → M.App W j x → M.App W j y

structure Sketch (R k W : V) : Prop where
  windows : h.Windows W
  close : ∀ j x, M.App W j x → h.CloseNode R j x
  miss : ∀ j l, M.E j M.N → M.AddTrace k j l → ∃ P,
    h.PrefixCap (M.succ l) h.tape P ∧ ∀ x, h.Projected R j x → ¬ M.App W j x → M.E x P
  thin : ∀ j l, M.E j M.N → M.AddTrace k j l → ∀ K, h.ClosedIn K →
    (∀ x, M.E x K → M.App W j x) → (∀ x, M.E x K → ¬ h.Projected R j x) →
    h.Fits (M.succ l) K

theorem make_sketch (rd : h.Reading A G R) (hk : M.E k M.N) : ∃ W, h.Sketch R k W := by
  obtain ⟨Y,ey⟩ := h.node_table
  obtain ⟨T,et⟩ := h.cap_table
  obtain ⟨D,fd,ed⟩ := h.projected_table rd
  obtain ⟨H,fh,eh⟩ := h.choose_panels et hk fd
  obtain ⟨W,_,ew⟩ := h.graph M.N h.tape (fun j x =>
    (∃ B, M.App H j B ∧ M.E x B) ∧ ∃ n y r t, M.App Y j (M.op n y) ∧
      M.App R y (M.op r t) ∧ M.Same n x r) (by unfold Same; zf_form)
  have ww (j x B) (jb : M.App H j B) :
      M.App W j x ↔ M.E x B ∧ h.CloseNode R j x := by
    constructor
    · intro e
      obtain ⟨_,_,⟨C,jc,xc⟩,n,y,r,t,d,a,s⟩ := (ew _ _).mp e
      exact ⟨h.app_unique fh jc jb ▸ xc,n,y,r,t,(ey _ _ _).mp d,a,s⟩
    · rintro ⟨xb,n,y,r,t,d,a,s⟩
      exact (ew _ _).mpr ⟨h.node_nat d,h.pow.mp (h.app_mem fh jb).2 _ xb,
        ⟨B,jb,xb⟩,n,y,r,t,(ey _ _ _).mpr d,a,s⟩
  refine ⟨W,?_,?_,?_,?_⟩
  · intro j hj
    obtain ⟨A',_,ja,_⟩ := fd.2 _ hj
    obtain ⟨B,_,jb,_⟩ := fh.2 _ hj
    obtain ⟨l,_,sum,_⟩ := h.add_total hk hj
    obtain ⟨m,hm,win⟩ := (eh _ _ _ _ ja jb sum).1
    by_cases ex : ∃ n y, h.Node j n y
    · obtain ⟨n,y,d⟩ := ex
      obtain ⟨i,hi,mi,ni⟩ := h.take_max hm d.1
      refine ⟨i,hi,?_⟩
      intro x u _ hu s e
      obtain ⟨xb,n',y',r,t,d',a,v⟩ := (ww _ _ _ jb).mp e
      obtain rfl := (h.node_unique d d').1
      exact (ww _ _ _ jb).mpr ⟨win.2 _ xb _ hu (same_cut s mi),_,_,_,_,d',a,
        same_join (same_flip (same_cut s ni)) v⟩
    refine ⟨m,hm,?_⟩
    intro x u _ _ _ e
    obtain ⟨_,_,_,_,_,d,_,_⟩ := (ww _ _ _ jb).mp e
    exact (ex ⟨_,_,d⟩).elim
  · intro j x e
    obtain ⟨_,_,_,n,y,r,t,d,a,s⟩ := (ew _ _).mp e
    exact ⟨n,y,r,t,(ey _ _ _).mp d,a,s⟩
  · intro j l hj sum
    obtain ⟨A',_,ja,_⟩ := fd.2 _ hj
    obtain ⟨B,_,jb,_⟩ := fh.2 _ hj
    obtain ⟨P,p,c⟩ := (eh _ _ _ _ ja jb sum).2.1
    refine ⟨P,((et _ _).mp p).2,?_⟩
    intro x px miss
    apply c _ ((ed _ _ ja _).mpr px)
    intro xb
    obtain ⟨n,y,t,d,a⟩ := px
    exact miss ((ww _ _ _ jb).mpr ⟨xb,n,y,x,t,d,a,fun _ _ _ => Iff.rfl⟩)
  · intro j l hj sum K ck sub dis
    obtain ⟨A',_,ja,_⟩ := fd.2 _ hj
    obtain ⟨B,_,jb,_⟩ := fh.2 _ hj
    obtain ⟨P,p,s⟩ := (eh _ _ _ _ ja jb sum).2.2 K ck
      (fun _ e => ((ww _ _ _ jb).mp (sub _ e)).1) (fun _ e a => dis _ e ((ed _ _ ja _).mp a))
    exact ⟨P,((et _ _).mp p).2,s⟩

end
end IU872.ZF.Ops.Model


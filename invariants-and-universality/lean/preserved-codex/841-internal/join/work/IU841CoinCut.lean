import IU841Native842

open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

open IU822Internal.DiagProb
theorem mulProduct (h : d.ZF) (t : IU822Internal.mul x y v) : IU842.nprod d.w x y v := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h
  unfold IU822Internal.mul at t
  simp only [memDef,succ822,graph822,app822,add822 h] at t
  obtain ⟨w,k,o,f,hw,nx,ny,_,sk,ho,hf,fo,fv,step⟩ := t
  obtain rfl := IU822Internal.zf_omega_unique (zf822 h) hw (omega822 h)
  obtain rfl := IU822Internal.zf_zero_unique (zf822 h) ho (zero822 h)
  have ind := z.induct
    (fun i => IU842.e i k → ∀ b, IU842.G f i b → IU842.nprod d.w x i b) (by fm)
    (by
      intro _ b fb
      exact apUnique hf fo fb ▸ z.prodZero x) (by
      intro i j _ sj ih jk b jb
      have iy : E i y := by
        have ij := (sj _).mpr (Or.inr rfl)
        rcases (sk j).mp jk with jy|rfl
        · exact h.transitiveNat _ ny _ jy _ ij
        · exact ij
      obtain ⟨l,a,c,sl,ia,lc,t⟩ := step i iy
      obtain rfl := h.unique sl sj
      obtain rfl := apUnique hf lc jb
      exact z.prodStep nx (ih ((sk _).mpr (.inl iy)) a ia) sl (traceSum h t))
  exact ind y ny ((sk _).mpr (.inr rfl)) v fv

theorem fraction822 (h : d.ZF) (a b : M) : fraction a b ↔ IU842.rat d.z d.w a b := by
  have ze : IU822Internal.zero b ↔ b = d.z :=
    ⟨fun u => IU822Internal.zf_zero_unique (zf822 h) u (zero822 h),
      fun e => e.symm ▸ zero822 h⟩
  unfold fraction
  rw [nat822 h,nat822 h,ze]
  rfl

theorem ratio822 (h : d.ZF) {a b c v : M}
    (ab : IU842.rat d.z d.w a b) (cv : IU842.rat d.z d.w c v) :
    ratioLT a b c v ↔ IU842.ratioLt d.w a b c v := by
  constructor
  · rintro ⟨s,t,as',ct,st⟩
    exact ⟨s,t,mulProduct h as',mulProduct h ct,(memDef _ _).mp st⟩
  · rintro ⟨s,t,as',ct,st⟩
    obtain ⟨u,au⟩ := IU822Internal.zf_mul (zf822 h) ((nat822 h _).mpr ab.1)
      ((nat822 h _).mpr cv.2.1)
    obtain ⟨w,cw⟩ := IU822Internal.zf_mul (zf822 h) ((nat822 h _).mpr cv.1)
      ((nat822 h _).mpr ab.2.1)
    obtain rfl := (zf842 h).prodUnique as' (mulProduct h au)
    obtain rfl := (zf842 h).prodUnique ct (mulProduct h cw)
    exact ⟨_,_,au,cw,(memDef _ _).mpr st⟩

theorem unitCut822 (h : d.ZF) {u : M} (cu : unitCut u) : IU842.cut d.z d.w u := by
  have z := zf842 h
  have rel : IU842.rel u (IU842.N d.w) (fun b => IU842.N d.w b ∧ b ≠ d.z) := by
    intro p hp
    obtain ⟨a,b,op,ab,_⟩ := cu.1 p ((memDef _ _).mpr hp)
    have t := (fraction822 h _ _).mp ab
    unfold IU822Internal.orderedPair IU822Internal.pairSet at op
    simp only [memDef] at op
    exact ⟨a,b,t.1,t.2,op⟩
  refine ⟨rel,?_,?_⟩
  · have no : d.o ≠ d.z := (diff h).symm
    have no' := nextN h h.inductiveNat.1 h.one
    refine ⟨d.o,d.o,⟨no',no',no⟩,?_⟩
    rintro ⟨p,hp,op⟩
    obtain ⟨a,b,op',_,ab⟩ := cu.1 p ((memDef _ _).mpr hp)
    unfold IU822Internal.orderedPair IU822Internal.pairSet at op'
    simp only [memDef] at op'
    obtain ⟨rfl,rfl⟩ := opUnique op' op
    exact z.irreflexive _ ((memDef _ _).mp ab)
  · intro a b ab
    rw [show IU842.G u a b = IU822Internal.app u a b from propext (app822 _ _ _).symm,
      cu.2 a b ((fraction822 h _ _).mpr ab)]
    constructor
    · rintro ⟨c,v,t,cv,r⟩
      have nc := (fraction822 h _ _).mp t
      exact ⟨c,v,(app822 _ _ _).mp cv,(z.cross ab.1 ab.2.1 nc.1 nc.2.1).mpr
        ((ratio822 h ab nc).mp r)⟩
    · rintro ⟨c,v,cv,r⟩
      have nc : IU842.rat d.z d.w c v := rel.typed cv
      exact ⟨c,v,(fraction822 h _ _).mpr nc,(app822 _ _ _).mpr cv,
        (ratio822 h ab nc).mpr ((z.cross ab.1 ab.2.1 nc.1 nc.2.1).mp r)⟩

theorem boundRatio (h : d.ZF) {a b i j m s : M} (ab : IU842.rat d.z d.w a b)
    (im : IU842.rat d.z d.w i m) (jm : IU842.rat d.z d.w j m) (t : d.na i j s) :
    IU842.sumBound d.z d.w a b i j m ↔ ratioLT a b s m := by
  let x : NatI h := ⟨a,ab.1⟩
  let y : NatI h := ⟨b,ab.2.1⟩
  let k : NatI h := ⟨i,im.1⟩
  let l : NatI h := ⟨j,jm.1⟩
  let n : NatI h := ⟨m,im.2.1⟩
  rw [ratio822 h ab ⟨t.2.2.1,im.2⟩,addUnique h t (addVal h k l)]
  exact (NN.budget (i := x) (j := y) (k := k) (l := l) (m := n)).trans
    (NN.ratio (i := x) (j := y) (k := k+l) (l := n)).symm

theorem sum822 (h : d.ZF) (ux : unitCut x) (uy : unitCut y) (uv : unitCut v)
    (a : sumCut x y v) : IU842.plus d.z d.w x y v := by
  have z := zf842 h
  have cx := unitCut822 h ux
  have cy := unitCut822 h uy
  have down := fun {u : M} (cu : IU842.cut d.z d.w u) =>
    (z.cut_iff_rounded.mp cu).2.2.1
  apply (z.plus_iff_cutSum cx cy).mpr
  refine ⟨z.cut_iff_rounded.mp (unitCut822 h uv),?_⟩
  intro r s rs
  constructor
  · intro rv
    obtain ⟨i,j,m,k,fi,fj,xi,yj,ak,lt⟩ :=
      (a r s ((fraction822 h _ _).mpr rs)).mp ((app822 _ _ _).mpr rv)
    have t := (add822 h _ _ _).mp ak
    have im := (fraction822 h _ _).mp fi
    have jm := (fraction822 h _ _).mp fj
    have lt' := (ratio822 h rs ⟨t.2.2.1,im.2⟩).mp lt
    rcases xi with iz|xi
    · obtain rfl := IU822Internal.zf_zero_unique (zf822 h) iz (zero822 h)
      have e := z.sumUnique (traceSum h t) (z.zeroSum jm.1)
      subst k
      rcases yj with jz|yj
      · obtain rfl := IU822Internal.zf_zero_unique (zf822 h) jz (zero822 h)
        obtain ⟨_,_,_,p,lt'⟩ := lt'
        have eq := z.prodUnique p (z.prodSwap (z.prodZero s))
        exact (z.empty _ (eq ▸ lt')).elim
      · exact .inr (.inl (down cy _ _ _ _ rs ((app822 _ _ _).mp yj) lt'))
    · rcases yj with jz|yj
      · obtain rfl := IU822Internal.zf_zero_unique (zf822 h) jz (zero822 h)
        obtain rfl := addUnique h t (addZero h im.1)
        exact .inl (down cx _ _ _ _ rs ((app822 _ _ _).mp xi) lt')
      · exact .inr (.inr ⟨i,j,m,(app822 _ _ _).mp xi,(app822 _ _ _).mp yj,
          (boundRatio h rs im jm t).mpr lt⟩)
  · intro t
    apply (app822 _ _ _).mp
    apply (a r s ((fraction822 h _ _).mpr rs)).mpr
    rcases t with rx|ry|⟨i,j,m,xi,yj,lt⟩
    · obtain ⟨i,m,fi,xi,lt⟩ := (ux.2 r s ((fraction822 h _ _).mpr rs)).mp
        ((app822 _ _ _).mpr rx)
      exact ⟨i,d.z,m,i,fi,⟨(nat822 h _).mpr h.inductiveNat.1,fi.2⟩,
        .inr xi,.inl (zero822 h),IU822Internal.zf_add_zero (zf822 h) fi.1 (zero822 h),lt⟩
    · obtain ⟨j,m,fj,yj,lt⟩ := (uy.2 r s ((fraction822 h _ _).mpr rs)).mp
        ((app822 _ _ _).mpr ry)
      obtain ⟨k,ak⟩ := addExists h h.inductiveNat.1 ((nat822 h _).mp fj.1)
      obtain rfl := z.sumUnique (traceSum h ak) (z.zeroSum ak.2.1)
      exact ⟨d.z,_,m,_,⟨(nat822 h _).mpr h.inductiveNat.1,fj.2⟩,fj,
        .inl (zero822 h),.inr yj,(add822 h _ _ _).mpr ak,lt⟩
    · have im : IU842.rat d.z d.w i m := cx.1.typed xi
      have jm : IU842.rat d.z d.w j m := cy.1.typed yj
      obtain ⟨k,ak⟩ := addExists h im.1 jm.1
      exact ⟨i,j,m,k,(fraction822 h _ _).mpr im,(fraction822 h _ _).mpr jm,
        .inr ((app822 _ _ _).mpr xi),.inr ((app822 _ _ _).mpr yj),
        (add822 h _ _ _).mpr ak,(boundRatio h rs im jm ak).mp lt⟩
end
end IU841.Link

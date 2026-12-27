import WholeSize1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

structure Copy (H : GroupCode M) (f : M.obj) : Prop where
  map : M.Map f G.carrier H.carrier
  inj : M.InjOn f G.carrier
  onto : M.Onto f G.carrier H.carrier
  unit : M.app f G.id = H.id
  prod : ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
    M.app f (G.prod x y) = H.prod (M.app f x) (M.app f y)
  inv : ∀ x, M.mem x G.carrier → M.app f (G.inverse x) = H.inverse (M.app f x)

theorem embed_range {X : M.obj} (h : M.AtMost X k) :
    ∃ S f, M.sub S k ∧ M.Map f X S ∧ M.InjOn f X ∧ M.Onto f X S := by
  obtain ⟨j,m,i⟩ := h
  obtain ⟨S,c⟩ := M.cut k (M.env j) (fun s => ∃ x, M.atPair (s 1) x (s 0)) (by sets16410)
  refine ⟨S,j,fun _ h => ((c _).mp h).1,⟨m.1,fun x hx => ⟨(c _).mpr
    ⟨(m.2 _ hx).1,x,(m.2 _ hx).2⟩,(m.2 _ hx).2⟩⟩,i,?_⟩
  intro y hy
  obtain ⟨_,x,hit⟩ := (c _).mp hy
  exact ⟨x,(pair_domain m hit).1,map_at m hit⟩

theorem ordinal_copy (size : M.AtMost G.carrier k) :
    ∃ H : GroupCode M, ∃ f, M.sub H.carrier k ∧ Copy G H f := by
  obtain ⟨S,f,sub,m,i,o⟩ := embed_range size
  obtain ⟨P,p⟩ := M.cartesian S S
  obtain ⟨V,hv⟩ := M.relate S S (push f (M.env G.inv))
    (fun s => ∃ x y, M.atPair (s 2) x (s 0) ∧ M.atPair (s 3) x y ∧
      M.atPair (s 2) y (s 1)) (by sets16410)
  change M.Rel S S V (fun a b => ∃ x y, M.atPair f x a ∧ M.atPair G.inv x y ∧
    M.atPair f y b) at hv
  obtain ⟨v,mv,ev⟩ := ZFCModel.select hv (fun a ha => by
    obtain ⟨x,hx,rfl⟩ := o a ha
    have e := m.2 _ (inverse_mem G hx)
    exact ⟨_,e.1,x,_,(m.2 _ hx).2,(G.unary.2 _ hx).2,e.2⟩)
  obtain ⟨W,hw⟩ := M.relate P S (push f (M.env G.mul))
    (fun s => ∃ a b x y z, s 0 = M.ordered a b ∧ M.atPair (s 2) x a ∧
      M.atPair (s 2) y b ∧ Mult M (s 3) x y z ∧ M.atPair (s 2) z (s 1))
    (by unfold Mult; sets16410)
  change M.Rel P S W (fun u c => ∃ a b x y z, u = M.ordered a b ∧ M.atPair f x a ∧
    M.atPair f y b ∧ Mult M G.mul x y z ∧ M.atPair f z c) at hw
  obtain ⟨w,mw,ew⟩ := ZFCModel.select hw (fun u hu => by
    obtain ⟨a,b,ha,hb,rfl⟩ := (p _).mp hu
    obtain ⟨x,hx,rfl⟩ := o a ha
    obtain ⟨y,hy,rfl⟩ := o b hb
    have e := m.2 _ (product_mem G hx hy)
    exact ⟨_,e.1,_,_,x,y,_,rfl,(m.2 _ hx).2,(m.2 _ hy).2,(mult_iff G hx hy).mpr rfl,e.2⟩)
  have pull {x y} (hx : M.mem x G.carrier) (hit : M.atPair f y (M.app f x)) : y = x :=
    i _ _ (pair_domain m hit).1 hx (map_at m hit)
  have vi (x) (hx : M.mem x G.carrier) :
      M.app v (M.app f x) = M.app f (G.inverse x) := by
    obtain ⟨y,z,ey,iz,ez⟩ := ev _ (m.2 _ hx).1
    obtain rfl := pull hx ey
    exact (map_at m ez).symm.trans (congrArg (M.app f) (map_at G.unary iz).symm)
  have mu (x y) (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
      M.productAt w (M.app f x) (M.app f y) = M.app f (G.prod x y) := by
    obtain ⟨_,_,u,r,z,eq,xu,yr,g,ez⟩ := ew _
      ((p _).mpr ⟨_,_,(m.2 _ hx).1,(m.2 _ hy).1,rfl⟩)
    obtain ⟨rfl,rfl⟩ := ordered_inj eq
    obtain rfl := pull hx xu
    obtain rfl := pull hy yr
    exact (map_at m ez).symm.trans (congrArg (M.app f) ((mult_iff G hx hy).mp g).symm)
  have ass (a b c) (ha : M.mem a S) (hb : M.mem b S) (hc : M.mem c S) :
      M.productAt w (M.productAt w a b) c = M.productAt w a (M.productAt w b c) := by
    obtain ⟨x,hx,rfl⟩ := o a ha
    obtain ⟨y,hy,rfl⟩ := o b hb
    obtain ⟨z,hz,rfl⟩ := o c hc
    rw [mu _ _ hx hy,mu _ _ hy hz,mu _ _ (product_mem G hx hy) hz,mu _ _ hx (product_mem G hy hz)]
    exact congrArg (M.app f) (G.assoc _ _ _ hx hy hz)
  have un (a) (ha : M.mem a S) :
      M.productAt w (M.app f G.id) a = a ∧ M.productAt w a (M.app f G.id) = a := by
    obtain ⟨x,hx,rfl⟩ := o a ha
    rw [mu _ _ G.unit_mem hx,mu _ _ hx G.unit_mem]
    exact ⟨congrArg (M.app f) (G.unit_law _ hx).1,congrArg (M.app f) (G.unit_law _ hx).2⟩
  have iv (a) (ha : M.mem a S) :
      M.productAt w (M.app v a) a = M.app f G.id ∧
      M.productAt w a (M.app v a) = M.app f G.id := by
    obtain ⟨x,hx,rfl⟩ := o a ha
    rw [vi _ hx,mu _ _ (inverse_mem G hx) hx,mu _ _ hx (inverse_mem G hx)]
    exact ⟨congrArg (M.app f) (G.inv_law _ hx).1,congrArg (M.app f) (G.inv_law _ hx).2⟩
  exact ⟨⟨S,w,M.app f G.id,v,(m.2 _ G.unit_mem).1,⟨P,p,mw⟩,mv,ass,un,iv⟩,f,sub,m,i,o,rfl,
    fun x y hx hy => (mu x y hx hy).symm,fun x hx => (vi x hx).symm⟩

end IU1796.Ground

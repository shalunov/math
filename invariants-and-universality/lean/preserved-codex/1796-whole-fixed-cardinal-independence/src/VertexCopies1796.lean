import WeightedRows1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {E Y L J : M.obj}

/-- A separate copy for each majorant and one last vertex for each old edge. -/
structure Copies (M : ZFCModel.{0}) (E Y L J : M.obj) : Prop where
  last : M.Map J E M.K
  last_inj : M.InjOn J E
  entry : ∀ y, M.mem y Y → M.atPair L y (M.app L y)
  functional : ∀ y l, M.atPair L y l → M.app L y = l
  copy : ∀ y, M.mem y Y → M.Map (M.app L y) M.K M.K
  unique : ∀ y z x u, M.mem y Y → M.mem z Y → M.mem x M.K → M.mem u M.K →
    M.app (M.app L y) x = M.app (M.app L z) u → y = z ∧ x = u
  separate : ∀ y x e, M.mem y Y → M.mem x M.K → M.mem e E →
    M.app (M.app L y) x ≠ M.app J e

theorem vertex_copies (v : M.AtMost E M.K) (w : Below M Y) :
    ∃ L J, Copies M E Y L J := by
  obtain ⟨i,m,k⟩ := v
  obtain ⟨a,ha,j,g,t⟩ := w
  obtain ⟨C,c⟩ := M.cartesian M.K (M.succ a)
  obtain ⟨p,h,u⟩ := prod_size M.laws.K_spec.1 c (M.refl_bound _) (successor_below ha).le
  have left (x y) (hx : M.mem x M.K) (hy : M.mem y Y) :
      M.mem (M.ordered x (M.app j y)) C :=
    prod_hit c hx ((M.mem_succ _ _).mpr (.inl (g.2 _ hy).1))
  have right (e) (he : M.mem e E) : M.mem (M.ordered (M.app i e) a) C :=
    prod_hit c (m.2 _ he).1 ((M.mem_succ _ _).mpr (.inr rfl))
  obtain ⟨r,hr⟩ := M.relate E M.K (push p (push i (M.env a)))
    (fun s => ∃ x z, M.atPair (s 3) (s 0) x ∧ z = M.ordered x (s 4) ∧ M.atPair (s 2) z (s 1))
    (by sets16410)
  change M.Rel E M.K r (fun e b => ∃ x z, M.atPair i e x ∧ z = M.ordered x a ∧ M.atPair p z b) at hr
  obtain ⟨J,d,l⟩ := ZFCModel.select hr (fun _ he => ⟨_,(h.2 _ (right _ he)).1,_,_,
    (m.2 _ he).2,rfl,(h.2 _ (right _ he)).2⟩)
  have eqJ (e) (he : M.mem e E) : M.app J e = M.app p (M.ordered (M.app i e) a) := by
    obtain ⟨x,z,hx,rfl,s⟩ := l _ he
    rw [map_at m hx,map_at h s]
  obtain ⟨F,o⟩ := M.map_space M.K M.K
  obtain ⟨r,hr⟩ := M.relate Y F (push p (M.env j))
    (fun s => ∀ x b z u, M.atPair (s 3) (s 0) b → z = M.ordered x b →
      M.atPair (s 1) x u → M.atPair (s 2) z u) (by sets16410)
  change M.Rel Y F r (fun y f => ∀ x b z u, M.atPair j y b → z = M.ordered x b →
    M.atPair f x u → M.atPair p z u) at hr
  obtain ⟨L,s,oL⟩ := ZFCModel.select hr (fun y hy => by
    obtain ⟨D,b⟩ := M.relate M.K M.K (push p (M.env (M.app j y)))
      (fun w => ∃ z, z = M.ordered (w 0) (w 3) ∧ M.atPair (w 2) z (w 1)) (by sets16410)
    change M.Rel M.K M.K D (fun x u => ∃ z, z = M.ordered x (M.app j y) ∧ M.atPair p z u) at b
    obtain ⟨f,mf,q⟩ := ZFCModel.select b (fun _ hx =>
      ⟨_,(h.2 _ (left _ _ hx hy)).1,_,rfl,(h.2 _ (left _ _ hx hy)).2⟩)
    refine ⟨f,(o _).mpr mf,?_⟩
    rintro x b z u e rfl e'
    obtain ⟨z,rfl,t⟩ := q _ (pair_domain mf e').1
    rw [map_at mf e',map_at g e] at t
    exact t)
  have copy (y) (hy : M.mem y Y) := (o _).mp (s.2 _ hy).1
  have eqL (x y) (hx : M.mem x M.K) (hy : M.mem y Y) :
      M.app (M.app L y) x = M.app p (M.ordered x (M.app j y)) :=
    (map_at h (oL _ hy _ _ _ _ (g.2 _ hy).2 rfl ((copy _ hy).2 _ hx).2)).symm
  refine ⟨L,J,d,?_,fun y hy => (s.2 y hy).2,fun _ _ e => map_at s e,copy,?_,?_⟩
  · intro e f he hf eq
    rw [eqJ _ he,eqJ _ hf] at eq
    exact k _ _ he hf (ordered_inj (u _ _ (right _ he) (right _ hf) eq)).1
  · intro y z x w hy hz hx hw eq
    rw [eqL _ _ hx hy,eqL _ _ hw hz] at eq
    obtain ⟨e,b⟩ := ordered_inj (u _ _ (left _ _ hx hy) (left _ _ hw hz) eq)
    exact ⟨t _ _ hy hz b,e⟩
  intro y x e hy hx he eq
  rw [eqL _ _ hx hy,eqJ _ he] at eq
  have b := (ordered_inj (u _ _ (left _ _ hx hy) (right _ he) eq)).2
  exact not_self M _ (b ▸ (g.2 _ hy).1)

end IU1796.Lower

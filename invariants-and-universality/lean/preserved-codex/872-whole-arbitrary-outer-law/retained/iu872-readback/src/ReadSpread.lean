import ReadRepresentative

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

variable {I K L f g : V}

variable {q W R p : V}
open ArrayData

def Spread (R : V) := ∀ k, M.E k M.N → ∃ n, M.E n M.N ∧
  ∀ t, M.E t h.tape → ∃ O, h.PrefixCap k h.tape O ∧
    ∀ x y, M.App R x y → M.Same n y t → M.E x O

theorem diffuse_window (a : h.DiffuseMap b W R) (hk : M.E k M.N) (ht : M.E t h.tape) :
    ∃ O n, h.PrefixCap k h.tape O ∧ M.E n M.N ∧
      ∀ x y, M.App R x y → M.Same n y t → M.E x O := by
  obtain ⟨P,cp,dom,cont⟩ := a.regular.pieces _ (h.ind.2 _ hk)
  obtain ⟨Q,cq,away⟩ := a.diffuse _ ht _ (h.ind.2 _ hk)
  obtain ⟨O,co,po,qo⟩ := h.cap_pair hk cp cq
  obtain ⟨D,_,ed⟩ := h.graph M.N h.tape
    (fun n x => ¬ M.E x O ∧ ∃ y, M.App R x y ∧ M.Same n y t) (by unfold Same; zf_form)
  apply Classical.byContradiction
  intro no
  have ex (n) (hn : M.E n M.N) : ∃ x, M.App D n x := by
    apply Classical.byContradiction
    intro f
    apply no
    refine ⟨O,n,co,hn,?_⟩
    intro x y e s
    exact Classical.byContradiction fun g => f
      ⟨_,(ed _ _).mpr ⟨hn,a.regular.sub _ (h.app_mem a.regular.ff e).1,g,y,e,s⟩⟩
  obtain ⟨x,hx,late⟩ := h.dyadic_compact_tape D (fun _ _ e => ((ed _ _).mp e).2.1) ex
  have xo : ¬ M.E x O := by
    intro e
    obtain ⟨n,hn,w⟩ := h.whole_eventual (h.cap_open co) e
    obtain ⟨_,_,_,_,v,s⟩ := late _ hn _ hn
    obtain ⟨_,hy,f,_⟩ := (ed _ _).mp v
    exact f (w _ (fun _ j => j) _ hy s)
  have xp := fun e => xo (po _ e)
  obtain ⟨y,hy,xy,_⟩ := a.regular.ff.2 _ (dom x hx xp)
  have eq : y = t := by
    apply h.fun_ext (h.space_iff.mp hy) (h.space_iff.mp ht)
    intro i hi v iv
    have hs := h.ind.2 _ hi
    obtain ⟨m,hm,each⟩ := cont x y _ xy xp hs
    obtain ⟨l,r,_,sl,d,s⟩ := late _ hm _ hs
    obtain ⟨_,_,ro,u,ru,ut⟩ := (ed _ _).mp d
    exact (ut _ (sl _ h.ord_next) v).mp
      ((each _ _ ru (fun e => ro (po _ e)) s _ h.ord_next v).mp iv)
  subst y
  exact away _ hx (fun e => xo (qo _ e)) _ xy ⟨h.turing_refl _,h.turing_refl _⟩

theorem diffuse_spread (a : h.DiffuseMap b W R) : h.Spread R := by
  intro k hk
  obtain ⟨T,et⟩ := h.cap_table
  obtain ⟨D,_,ed⟩ := h.graph M.N h.tape
    (fun n t => ¬ ∃ O, M.App T k O ∧ ∀ x y, M.App R x y → M.Same n y t → M.E x O)
    (by unfold Same; zf_form)
  apply Classical.byContradiction
  intro no
  have ex (n) (hn : M.E n M.N) : ∃ t, M.App D n t := by
    apply Classical.byContradiction
    intro f
    apply no
    refine ⟨n,hn,?_⟩
    intro t ht
    apply Classical.byContradiction
    intro miss
    apply f
    refine ⟨_,(ed _ _).mpr ⟨hn,ht,?_⟩⟩
    rintro ⟨O,e,c⟩
    exact miss ⟨O,((et _ _).mp e).2,c⟩
  obtain ⟨t,ht,late⟩ := h.dyadic_compact_tape D (fun _ _ e => ((ed _ _).mp e).2.1) ex
  obtain ⟨O,n,co,hn,hit⟩ := h.diffuse_window a hk ht
  obtain ⟨m,u,_,le,e,s⟩ := late _ hn _ hn
  exact ((ed _ _).mp e).2.2 ⟨O,(et _ _).mpr ⟨hk,co⟩,
    fun _ _ xy yu => hit _ _ xy (same_join (same_cut yu le) (same_flip s))⟩

def MissesLower (R : V) := ∀ v, M.E v h.tape →
  h.TapeFull (fun x => ∀ u, M.App R x u → ¬ h.TuringLe u v)

def TapeObstruction := ∃ b W R, h.DiffuseMap b W R ∧ h.Spread R ∧ h.MissesLower R

end
end IU872.ZF.Ops.Model

namespace IU872.ZF.ZFAD
universe u
variable {V : Type u} {E : V → V → Prop} (z : ZFAD E)
set_option maxHeartbeats 5000000
noncomputable section
variable {k A G R T D H I a J b q L S U W : V}


theorem diffuse_lower (a : z.model.DiffuseMap b W R) : z.model.MissesLower R := by
  let h := z.model
  let M := z.ops
  intro v hv k hk
  obtain ⟨r,typed,un,all⟩ := h.match_programs hv
  let p := fun j O => ∀ x u, M.App R x u → M.App r j u → M.E x O
  obtain ⟨O,co,eo⟩ := z.prefix_spill hk p (by unfold p; zf_form) (by
    intro j l hj sum
    by_cases e : ∃ u, M.E u h.tape ∧ M.App r j u
    · obtain ⟨u,hu,ju⟩ := e
      obtain ⟨m,hm,_,uniq⟩ := h.add_total hk hj
      obtain rfl := uniq _ sum
      obtain ⟨P,cp,hit⟩ := a.diffuse u hu _ (h.ind.2 _ hm)
      refine ⟨P,cp,?_⟩
      intro x t xt jt
      obtain rfl := un _ _ _ ju jt
      exact Classical.byContradiction fun f => hit _ (a.regular.sub _ (h.app_mem a.regular.ff xt).1)
        f _ xt ⟨h.turing_refl _,h.turing_refl _⟩
    exact ⟨_,h.cap_nothing _,fun _ _ xu ju => (e ⟨_,(h.app_mem a.regular.ff xu).2,ju⟩).elim⟩)
  refine ⟨O,co,?_⟩
  intro x _ xo u xu le
  obtain ⟨j,ju⟩ := all u (h.partial_tape (h.app_mem a.regular.ff xu).2) le
  obtain ⟨_,sub,hit⟩ := eo _ (typed _ _ ju).1
  exact xo (sub _ (hit _ _ xu ju))

theorem tape_obstruction (d : z.model.Degrees D q L) (bad : z.model.SingleObstruction D q L) :
    z.model.TapeObstruction := by
  obtain ⟨_,_,_,_,_,e⟩ := bad
  obtain ⟨R,rep⟩ := z.model.read_representative d e
  have a := z.model.representative_map d rep
  exact ⟨_,_,R,a,z.model.diffuse_spread a,z.diffuse_lower a⟩

end
end IU872.ZF.ZFAD


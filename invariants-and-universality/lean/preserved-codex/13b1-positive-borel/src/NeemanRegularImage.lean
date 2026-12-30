import NeemanCommon
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {X Y σ ρ H D : M.obj}

private theorem last_nat (M : ZFCModel.{0}) :
    ∀ n, M.mem n M.omega → (∃ x, M.mem x n) →
      ∃ y, M.mem y n ∧ ∀ z, M.mem z n → z = y ∨ M.mem z y := by
  refine M.induct (M.env M.empty) (fun v => (∃ x, M.mem x (v 0)) →
    ∃ y, M.mem y (v 0) ∧ ∀ z, M.mem z (v 0) → z = y ∨ M.mem z y) (by sets16410) ?_ ?_
  · rintro ⟨x,m⟩
    exact (M.laws.empty_spec x m).elim
  intro n _ _ _
  exact ⟨n,at_top _ _,fun z m => ((M.mem_succ _ z).mp m).symm⟩

theorem image_omega (el : Elementary M Y X σ) (ty : M.isTrans Y) (tx : M.isTrans X)
    (oy : M.mem M.omega Y) : M.app σ M.omega = M.omega := by
  have q := el.ordinal_sub_image ty tx oy M.omega_ord
  have io := el.map_ordinal tx oy M.omega_ord
  rcases ord_compare M.omega_ord io with s|lt
  · exact M.laws.ext _ _ fun i => ⟨s i,q i⟩
  have exists' := (member M 2 1).some 2
  have last := ((member M 3 1).imp ((equal M 3 2).or (member M 3 2))).all 3
  have t := el.transfer3 (((member M 1 0).imp
    (exists'.imp (((member M 2 1).and last).some 2))).all 1) oy oy oy
  have ox := tx _ (el.1.2 _ oy).1 _ lt
  have z := M.laws.infinity.1.1
  obtain ⟨y,_,yw,l⟩ := t.mp (by
    rintro n _ nw ⟨i,_,m⟩
    obtain ⟨y,yn,k⟩ := last_nat M n nw ⟨i,m⟩
    exact ⟨y,ty _ oy _ (M.omega_ord.1 _ nw _ yn),yn,fun z _ => k z⟩)
    _ ox lt ⟨_,tx _ ox _ z,z⟩
  have sw := M.laws.infinity.1.2 _ yw
  have a := at_top M y
  rcases l _ (tx _ ox _ sw) sw with e|e
  · change M.succ y = y at e
    exact (not_self M _ (show M.mem y y by rwa [e] at a)).elim
  exact (not_self M _ (M.omega_ord.2.1 _ yw _ e _ a)).elim

private def CofinalIn (M : ZFCModel.{0}) (X d ρ : M.obj) :=
  ∃ f, M.mem f X ∧ MapInRank M X d ρ f ∧
    ∀ x, M.mem x X → M.mem x ρ → ∃ i, M.mem i X ∧ M.mem i d ∧
      ∃ y, M.mem y X ∧ graphIn M X f i y ∧ (x = y ∨ M.mem x y)

private theorem cofinal_test (M : ZFCModel.{0}) :
    Adm M (fun X v => CofinalIn M X (v 0) (v 1)) := by
  have g := graphIn_adm M 3 5 6 (by decide) (by decide) (by decide)
  have s := (g.and ((equal M 4 6).or (member M 4 6))).some 6
  have a := ((member M 4 1).imp (((member M 5 0).and s).some 5)).all 4
  exact ((mapInRank_adm M).and a).some 3

private theorem cofinal_iff (tx : M.isTrans X) (ox : M.mem M.omega X) (rx : M.mem ρ X) :
    NoOmegaCofinal M X ρ ↔ ¬ CofinalIn M X M.omega ρ := by
  constructor
  · rintro h ⟨f,fx,q,r⟩
    have m := (mapInRank_iff tx ox rx fx).mp q
    apply h _ fx m
    intro x xr
    obtain ⟨i,ix,iw,y,yx,g,k⟩ := r _ (tx _ rx _ xr) xr
    exact ⟨i,iw,by rw [map_at m ((graphIn_iff tx fx ix yx).mp g)];exact k⟩
  intro h f fx m co
  apply h
  refine ⟨_,fx,(mapInRank_iff tx ox rx fx).mpr m,fun x _ xr => ?_⟩
  obtain ⟨i,iw,d⟩ := co _ xr
  have ix := tx _ ox _ iw
  have yx := tx _ rx _ (m.2 _ iw).1
  exact ⟨i,ix,iw,_,yx,(graphIn_iff tx fx ix yx).mpr (m.2 _ iw).2,d⟩

theorem regular_image (r : RegularCut M Y ρ H D) (w : M.mem M.omega ρ)
    (el : Elementary M Y X σ) (tx : M.isTrans X) (sy : M.mem (M.succ ρ) Y) :
    RegularCut M X (M.app σ ρ) (M.app σ H) (M.app σ D) ∧ M.mem M.omega (M.app σ ρ) := by
  have h := r.hist.shift el tx sy
  have ty := r.hist.trans
  have a := r.hist.height
  have oy := ty _ a _ w
  have eq := image_omega el ty tx oy
  have ow := (el.mem_iff oy a).mpr w
  rw [eq] at ow
  refine ⟨⟨h,el.atPair ty tx r.hist.book r.top,?_,?_⟩,ow⟩
  · intro i ip
    have t := el.transfer3 (((member M 1 0).imp
      (((member M 2 0).and (member M 1 2)).some 2)).all 1) a a a
    obtain ⟨j,_,jp,ij⟩ := t.mp (fun x _ xr =>
      ⟨_,ty _ a _ (r.lim _ xr),r.lim _ xr,at_top _ _⟩) _ (tx _ h.height _ ip) ip
    have s : M.sub (M.succ i) j := fun x hx =>
      ((M.mem_succ _ _).mp hx).elim (h.ord.2.1 _ jp _ ij _) (fun u => u.symm ▸ ij)
    rcases ord_compare (next_ordinal (ord_mem h.ord ip)) (ord_mem h.ord jp) with l|l
    · have e : j = M.succ i := M.laws.ext _ _ fun z => ⟨l z,s z⟩
      exact e ▸ jp
    exact h.ord.1 _ jp _ l
  · have u : CofinalIn M Y M.omega ρ ↔ CofinalIn M X (M.app σ M.omega) (M.app σ ρ) :=
      el.transfer3 (cofinal_test M) oy a a
    rw [eq] at u
    exact (cofinal_iff tx (tx _ h.height _ ow) h.height).mpr
      (fun d => (cofinal_iff ty oy a).mp r.cf (u.mpr d))

end IU13B1.Neeman

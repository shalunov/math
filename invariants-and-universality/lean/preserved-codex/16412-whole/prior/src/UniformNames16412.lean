import ExactSpectrum16412

/-! A simultaneous internal reader and section for every ground label set.
The family version uses one coded graph even when the family is new. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3400000
namespace IU16410.Spectrum
open ZFCModel
universe u

variable {M : ZFCModel.{u}} {A B D G r s : M.obj}

structure NameSection (N : ZFCModel.{u}) (A B G r s : N.obj) : Prop where
  reader : N.Map r B (N.power A)
  evaluation : ∀ a, N.mem a B → ∀ x, N.mem x A →
    (N.mem x (N.app r a) ↔ ∃ p, N.mem p G ∧ N.atPair a x p)
  choice : N.Map s (N.power A) B
  reads : ∀ y, N.mem y (N.power A) → N.app r (N.app s y) = y

theorem NameSection.injective (h : NameSection M A B G r s) : M.InjOn s (M.power A) := by
  intro x y hx hy e
  exact (h.reads _ hx).symm.trans ((congrArg (M.app r) e).trans (h.reads _ hy))

theorem NameSection.family (h : NameSection M A B G r s) {f} (hf : M.Map f D (M.power A)) :
    ∃ t, M.Map t D B ∧ (M.InjOn f D → M.InjOn t D) ∧
      ∀ i, M.mem i D → M.app r (M.app t i) = M.app f i ∧
        ∀ x, M.mem x A → (M.mem x (M.app f i) ↔
          ∃ p, M.mem p G ∧ M.atPair (M.app t i) x p) := by
  obtain ⟨t,ht,e⟩ := pull_graph hf h.choice
  have eq (i) (hi : M.mem i D) : M.app r (M.app t i) = M.app f i := by
    rw [e _ hi,h.reads _ (hf.2 _ hi).1]
  refine ⟨t,ht,?_,?_⟩
  · intro inj i j hi hj et
    exact inj _ _ hi hj ((eq _ hi).symm.trans ((congrArg (M.app r) et).trans (eq _ hj)))
  · intro i hi
    refine ⟨eq _ hi,?_⟩
    intro x hx
    rw [← eq _ hi]
    exact h.evaluation _ (ht.2 _ hi).1 _ hx

theorem ordinary_section (E : CohenExtension.{u}) {A P C : E.ground.obj}
    (hp : ∀ p, E.ground.mem p P ↔ E.ground.AddCondition p)
    (hc : E.ground.Product A P C) :
    ∃ r s, NameSection E.extension (E.includeGround A) (E.includeGround (E.ground.power C))
      E.generic r s := by
  let N := E.extension
  let V := E.ground
  let i := E.includeGround
  let B := i (V.power C)
  obtain ⟨R,hR⟩ := N.relate B (i A) (N.env E.generic)
    (fun t => ∃ p, N.mem p (t 2) ∧ N.atPair (t 0) (t 1) p) (by sets16410)
  obtain ⟨r,hr,read⟩ := N.sections B (i A) R
  have ev (a) (ha : N.mem a B) (x) (hx : N.mem x (i A)) :
      N.mem x (N.app r a) ↔ ∃ p, N.mem p E.generic ∧ N.atPair a x p :=
    (read _ ha _ hx).trans (hR.2 _ _ ha hx)
  have onto : N.Onto r B (N.power (i A)) := by
    intro y hy
    have sub := (N.laws.power_spec _ _).mp hy
    obtain ⟨a,values,h⟩ := ordinarySubsetNames_of_model E _ _ sub
    have code : N.mem (i a) B := by
      apply (E.toGenericPair.lift_mem _ _).mpr
      apply (V.laws.power_spec _ _).mpr
      intro z hz
      obtain ⟨x,p,hx,m,e⟩ := values _ hz
      exact (hc _).mpr ⟨x,p,hx,(hp _).mpr m,e⟩
    have agree (z) (hz : N.mem z (i A)) : N.mem z (N.app r (i a)) ↔ N.mem z y := by
      obtain ⟨x,hx,rfl⟩ := (E.membership _ _).mp hz
      refine (ev _ code _ hz).trans (Iff.trans ?_ (h _ hx).symm)
      constructor
      · rintro ⟨p,hp',m⟩
        obtain ⟨q,hq,rfl⟩ := E.conditions _ hp'
        exact ⟨q,hq,hp',(E.toGenericPair.lift_atPair _ _ _).mp m⟩
      · rintro ⟨p,_,hg,m⟩
        exact ⟨_,hg,(E.toGenericPair.lift_atPair _ _ _).mpr m⟩
    refine ⟨_,code,N.laws.ext _ _ ?_⟩
    intro x
    exact ⟨fun m => (agree _ ((N.laws.power_spec _ _).mp (hr.2 _ code).1 _ m)).mp m,
      fun m => (agree _ (sub _ m)).mpr m⟩
  obtain ⟨t,ht⟩ := N.relate (N.power (i A)) B (N.env r)
    (fun v => N.atPair (v 2) (v 1) (v 0)) (by sets16410)
  obtain ⟨s,hs,x⟩ := select ht (by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := onto _ hy
    exact ⟨a,ha,(hr.2 _ ha).2⟩)
  exact ⟨r,s,hr,ev,hs,fun _ hy => map_at hr (x _ hy)⟩

/-- The ordinary code space itself has exactly the successor size in
the extension, simultaneously with its internal evaluation quotient. -/
theorem comparison (E : CohenExtension.{u}) {b l : E.extension.obj}
    (hb : E.extension.Next E.extension.K b) (hl : E.extension.InfiniteCard l)
    (hk : E.extension.sub l E.extension.K) (h2 : E.extension.sub E.extension.omegaTwo l) :
    ∃ A P C, E.includeGround A = l ∧ E.ground.Card A ∧
      (∀ p, E.ground.mem p P ↔ E.ground.AddCondition p) ∧ E.ground.Product A P C ∧
      E.extension.Equinum (E.includeGround (E.ground.power C)) b ∧
      ∃ r s, NameSection E.extension l (E.includeGround (E.ground.power C)) E.generic r s := by
  let N := E.extension
  let V := E.ground
  have pr := E.preserve E.ccc
  obtain ⟨A,_,rfl⟩ := pr.ordinals l hl.1.1
  obtain ⟨P,hp,ep⟩ := E.size
  obtain ⟨C,hc⟩ := V.cartesian A P
  obtain ⟨r,s,sec⟩ := ordinary_section E hp hc
  refine ⟨A,P,C,rfl,(pr.card _).mpr hl.1,hp,hc,?_,r,s,sec⟩
  have sub : V.sub A V.K := by
    intro x hx
    apply (E.toGenericPair.lift_mem _ _).mp
    rw [pr.K]
    exact hk _ ((E.toGenericPair.lift_mem _ _).mpr hx)
  have le := prod_le (M := V) V.laws.K_spec.1 hc (sub_bound (M := V) sub)
    (small_of_equinum (M := V) ep)
  obtain ⟨k,hnext,eq⟩ := E.gch _ V.laws.K_spec.1
  have upper := E.toGenericPair.lift_bound
    (trans (M := V) (power_mono (M := V) le) (small_of_equinum (M := V) eq))
  rw [next_unique (M := N) (next_lift E hnext) hb] at upper
  exact antisymm (M := N) upper (trans (M := N)
    (sym_bound (M := N) (powers_large E hl hk h2 hb)) ⟨s,sec.choice,sec.injective⟩)

end IU16410.Spectrum

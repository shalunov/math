import IU13BNativeTwoClosedBody
import LoomPack

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

namespace IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Rise

variable {M E : ZFCModel.{0}} (e : Inclusion M E)

private theorem app_image {p A B x : M.obj} (m : M.Map p A B) (hx : M.mem x A) :
    E.app (e.j p) (e.j x) = e.j (M.app p x) :=
  map_at (lift_map e m) ((e.graph _ _ _).mpr (m.2 _ hx).2)

private theorem lifted_nat (x : E.obj) (h : E.mem x E.omega) :
    ∃ y, M.mem y M.omega ∧ e.j y = x :=
  (e.members _ _).mp (e.natural.symm ▸ h)

private theorem natmap_image {p A : M.obj} (m : M.Map p A M.omega) :
    E.Map (e.j p) (e.j A) E.omega := by
  rw [←e.natural]
  exact lift_map e m

private theorem omegamap_image {p : M.obj} (m : M.Map p M.omega M.omega) :
    E.Map (e.j p) E.omega E.omega := by
  rw [←e.natural]
  exact lift_map e m

/-- The literal old NOR program and its ordinal rank map are still the
same internal program in the receiving model. -/
theorem circuit_image {A L R f : M.obj} (w : Circuit M A L R f) :
    Circuit E (e.j A) (e.j L) (e.j R) (e.j f) := by
  obtain ⟨u,um,ui⟩ := w.1
  refine ⟨⟨e.j u,natmap_image e um,lift_inj e um ui⟩,lift_map e w.2.1,?_⟩
  intro x y hX hY xy
  obtain ⟨a,ha,rfl⟩ := (e.members _ _).mp hX
  obtain ⟨b,hb,rfl⟩ := (e.members _ _).mp hY
  rw [app_image e w.2.1 ha,app_image e w.2.1 hb,e.mem]
  exact w.2.2 _ _ ha hb ((e.graph _ _ _).mp xy)

variable {A I z B D L K t b x v : M.obj}

/-- Keep the exact old numeric codebook, not just an existential fresh
one. All model-natural addresses and genuine code maps are preserved. -/
theorem codebook_image (c : Codebook M A I z B D) :
    Codebook E (e.j A) (e.j I) (e.j z) (e.j B) (e.j D) := by
  refine ⟨natmap_image e c.idx,lift_inj e c.idx c.idxInj,?_ ,
    omegamap_image e c.bits,omegamap_image e c.children,?_ ,?_ ,?_ ,?_ ,?_⟩
  · rw [←e.natural,e.mem]
    exact c.zeroNat
  · rw [←e.natural]
    exact lift_inj e c.bits c.injectBits
  · rw [←e.natural]
    exact lift_inj e c.children c.injectChildren
  · intro i j ei ej dj
    obtain ⟨a,aw,rfl⟩ := lifted_nat e i ei
    obtain ⟨b,bw,rfl⟩ := lifted_nat e j ej
    rw [app_image e c.bits aw,app_image e c.children bw] at dj
    exact c.different _ _ aw bw (e.inj _ _ dj)
  · intro i ei bad
    obtain ⟨a,aw,rfl⟩ := lifted_nat e i ei
    rw [app_image e c.bits aw] at bad
    exact c.bitNeg _ aw (e.inj _ _ bad)
  · intro i ei bad
    obtain ⟨a,aw,rfl⟩ := lifted_nat e i ei
    rw [app_image e c.children aw] at bad
    exact c.childNeg _ aw (e.inj _ _ bad)

theorem read_image_iff (c : Codebook M A I z B D) (bm : M.Map b M.omega M.omega)
    (h : M.mem x A) :
    Read E (e.j I) (e.j b) (e.j x) (e.j v) ↔ Read M I b x v := by
  rw [read_at (codebook_image e c) (omegamap_image e bm) ((e.mem _ _).mpr h),
    app_image e c.idx h,app_image e bm (c.idx.2 _ h).1,read_at c bm h]
  exact ⟨e.inj _ _,congrArg e.j⟩

/-- Recompute the same frozen circuit on ANY actual real of the receiving
model, rather than using the membership in an old evaluated Borel set. -/
theorem rebuilt_inclusion_certificate {R f : M.obj}
    (c : Codebook M A I z B D) (w : Circuit M A L R f)
    {t : E.obj} (h : real E t) :
    ∃ b, E.Map b E.omega E.omega ∧ Valid E (e.j A) (e.j L) (e.j K) (e.j I)
      (e.j z) (e.j B) (e.j D) t b ∧
      ∀ x, E.mem x (e.j A) →
        (Read E (e.j I) b x (e.j z) ↔ Lit E (e.j A) (e.j L) (e.j K) t x) := by
  have w' := circuit_image e w
  have c' := codebook_image e c
  obtain ⟨F,settled,_⟩ := solved w' (e.j K) t
  obtain ⟨b,bm,valid,_⟩ := actual_certificate_of_settled c' h settled
  exact ⟨b,bm,valid,actual_certificate_reads_lit c' w' bm valid⟩

end IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate

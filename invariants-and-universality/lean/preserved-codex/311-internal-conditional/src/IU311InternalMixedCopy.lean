import IU311InternalCrossTables

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2850000
set_option maxRecDepth 9500

def jointDomain (M : Model.{u}) (q : N M) :=
  if lo q = 0 then widePattern M (hi q) else (lo (hi q)).v
def jointNumber (M : Model.{u}) (q : N M) :=
  if lo q = 0 then wideNumber M (hi q) else numeralNumber M (lo (hi q))

def jointDomains (M : Model.{u}) := tab M M.omega (fun q => jointDomain M (asN M q))
def jointNumbers (M : Model.{u}) := tab M M.omega (fun q => jointNumber M (asN M q))

def JointTarget (M : Model.{u}) (I ar L J len O : M.obj) (q : N M) (x : M.obj) :=
  if lo q = 0 then WidePatternTarget M I ar L J len O (hi q) x else
    PatternCrossTarget M I ar L (lo (hi q)) (lo (hi (hi q))) (lo (hi (hi (hi q))))
      (lo (hi (hi (hi (hi q))))) (hi (hi (hi (hi (hi q))))) x

variable {Γ : Type u} {A : Ctx M Γ}

theorem vJointDomain {q : Γ → N M} (hq : Num A q) :
    V A (fun s => jointDomain M (q s)) :=
  V.ite (hq.lo.eq (Num.const 0)) (vWiderDomain (vPatternDomain hq.hi)) hq.hi.lo.v
theorem vJointNumber {q : Γ → N M} (hq : Num A q) :
    V A (fun s => jointNumber M (q s)) :=
  V.ite (hq.lo.eq (Num.const 0)) (vWiderNumber (vPatternDomain hq.hi) (vPatternNumber hq.hi))
    (vNumeralNumber hq.hi.lo)

theorem jointDomains_read (q : N M) : read M (jointDomains M) q.v = jointDomain M q := by
  have e := (tab_spec _ (vJointDomain (Num.norm (V.root M)))).2 _ q.ok
  rwa [asN_v] at e
theorem jointNumbers_read (q : N M) : read M (jointNumbers M) q.v = jointNumber M q := by
  have e := (tab_spec _ (vJointNumber (Num.norm (V.root M)))).2 _ q.ok
  rwa [asN_v] at e

theorem joint_numbered (q : N M) :
    Injects M (jointDomain M q) (jointNumber M q) ∧
    ∀ i, M.mem i (jointDomain M q) → M.mem (read M (jointNumber M q) i) M.omega := by
  unfold jointDomain jointNumber
  by_cases z : lo q = 0
  · simp only [ite_eq_left z]
    exact wide_pattern_numbered _
  · simp only [ite_eq_right z]
    exact numeralNumber_spec _

theorem dJointTarget {I ar L J len O : M.obj} {q : Γ → N M} {x : Γ → M.obj} (hq : Num A q) (hx : V A x) :
    D A (fun t => JointTarget M I ar L J len O (q t) (x t)) := by
  unfold JointTarget
  let e := hq.lo.eq (Num.const 0)
  have a := dWidePatternTarget (I:=I) (ar:=ar) (L:=L) (J:=J) (len:=len) (O:=O) hq.hi hx
  have b := dPatternCrossTarget (I:=I) (ar:=ar) (Ops:=L)
    hq.hi.lo hq.hi.hi.lo hq.hi.hi.hi.lo hq.hi.hi.hi.hi.lo hq.hi.hi.hi.hi.hi hx
  refine ((e.and a).or (e.neg.and b)).congr ?_
  intro t
  by_cases h : lo (q t) = 0 <;> simp only [h,ite_true,ite_false,not_true_eq_false,not_false_eq_true,
    true_and,false_and,or_false,false_or]

theorem joint_residual {I ar L J len O : M.obj} (ad : AD M)
    (fam : Family M I ar L (Xh M)) (ord : Family M J len O M.Ordinal) (q : N M) :
    Residual M (jointDomain M q) M.empty (JointTarget M I ar L J len O q) := by
  unfold jointDomain JointTarget
  by_cases e : lo q = 0
  · simp only [ite_eq_left e]
    exact wide_pattern_residual ad fam ord _
  · simp only [ite_eq_right e]
    exact pattern_cross_residual ad fam _ _ _ _ _

def crossCode (n p q u v : N M) : N M := cp 1 (cp n (cp p (cp q (cp u v))))

theorem crossCode_domain (n p q u v : N M) : jointDomain M (crossCode n p q u v) = n.v := by
  simp only [jointDomain,crossCode,lo_cp,hi_cp,ite_eq_right (show (1 : N M) ≠ 0 from nz)]

theorem crossCode_iff {I ar L J len O x : M.obj} (n p q u v : N M) :
    JointTarget M I ar L J len O (crossCode n p q u v) x ↔ PatternCrossTarget M I ar L n p q u v x := by
  simp only [JointTarget,crossCode,lo_cp,hi_cp,ite_eq_right (show (1 : N M) ≠ 0 from nz)]

def OnMixedCopy (M : Model.{u}) (I ar L J len O P K : M.obj) : Prop :=
  Raw M P K ∧
  (∀ (q : N M) t, Vector M (lo q).v t → patternColumns M q = shapeRoster M (lo q).v t →
    ∀ r : Real M, ∃ x, RealizedWide M I ar L J len O K (build M (rawBank M P)) q t r x) ∧
  ∀ (n p q : N M) (a b f g x : M.obj),
    Locations M n.v a (patternDomain M p) f → Locations M n.v b (patternDomain M q) g →
    ArrayOn M n.v x → Injects M n.v x → (∀ i, M.mem i n.v → InPool M P (read M x i)) →
    ∀ i, M.mem i I → read M ar i = (lo p).v → ∀ j, M.mem j I → read M ar j = (lo q).v →
      Cross M a b (commonRoles M a b) (patternDomain M p) f (listAtPattern M ar L p i)
        (patternDomain M q) g (listAtPattern M ar L q j) x

/-- Single actual pool shared between all wide argument patterns and
all true finite overlap configurations. No independent copy per
pattern, per operator, or per pair of marks. -/
theorem actual_mixed_copy {I ar L J len O : M.obj} (ad : AD M)
    (fam : Family M I ar L (Xh M)) (ord : Family M J len O M.Ordinal) :
    ∃ P K, OnMixedCopy M I ar L J len O P K := by
  let Ds := jointDomains M
  let Ns := jointNumbers M
  let W (q x : M.obj) := JointTarget M I ar L J len O (asN M q) x
  have fi (q : N M) : Injects M (read M Ds q.v) (read M Ns q.v) := by
    rw [jointDomains_read,jointNumbers_read]
    exact (joint_numbered q).1
  have fn' (q : N M) : ∀ i, M.mem i (read M Ds q.v) → M.mem (read M (read M Ns q.v) i) M.omega := by
    rw [jointDomains_read,jointNumbers_read]
    exact (joint_numbered q).2
  have dc : D (base M).up (fun a => W a.1 a.2) :=
    dJointTarget (Num.norm (V.root M)).up (V.last (base M))
  have res (q : N M) : Residual M (read M Ds q.v) M.empty (W q.v) := by
    rw [jointDomains_read]
    unfold W
    rw [asN_v]
    exact joint_residual ad fam ord q
  obtain ⟨Gs,_,bank⟩ := actual_choose_varying_tests ad fi fn' W dc res
  obtain ⟨P,K,_,raw,test⟩ := actual_family_raw_good_sections fi fn' (fun q => (bank q).1)
  have all (q : N M) : RawGoodSections M (jointDomain M q) (read M Gs q.v) P := by
    have t := test q
    rwa [jointDomains_read] at t
  have pass (q : N M) (x : M.obj) (hx : Fits M (jointDomain M q) M.empty x)
      (p : Pass M (read M Gs q.v) x) : JointTarget M I ar L J len O q x := by
    have h := (bank q).2
    rw [jointDomains_read] at h
    have out := h x hx p
    unfold W at out
    rwa [asN_v] at out
  refine ⟨laterPools M P,firstPool M P,raw_tail raw.raw,?_,?_⟩
  · intro q t ht shape r
    let c := cp 0 q
    have e : jointDomain M c = widePattern M q := by simp only [c,jointDomain,lo_cp,hi_cp,ite_true]
    have g := all c
    rw [e] at g
    refine wide_pattern_realization q raw.raw g (fun x hx m => ?_) t ht shape r
    have z := pass c x (e.symm ▸ hx) m
    simpa only [c,JointTarget,lo_cp,hi_cp,ite_true] using z
  · intro n p q a b f g x l r hx inj pool i hi ni j hj nj
    obtain ⟨u,ea,ef⟩ := encode_exact_roles l (pattern_numbered p).1 (pattern_numbered p).2
    obtain ⟨v,eb,eg⟩ := encode_exact_roles r (pattern_numbered q).1 (pattern_numbered q).2
    let c := crossCode n p q u v
    have e := crossCode_domain n p q u v
    have mg := all c
    rw [e] at mg
    have good := passed_finite_pool_board mg (small_nat n) hx inj
      (fun i hi => in_later_in_original (pool i hi))
    have z := (crossCode_iff n p q u v).mp (pass c x (e.symm ▸ ⟨hx,empty_sub _⟩) good)
    dsimp only [PatternCrossTarget] at z
    rw [ea,eb,ef,eg] at z
    have print := z l r i hi ni j hj nj
    exact Classical.byContradiction fun hn => print ((bad_cross_iff _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hx,hn⟩)

end IU311Internal

#print axioms IU311Internal.actual_mixed_copy

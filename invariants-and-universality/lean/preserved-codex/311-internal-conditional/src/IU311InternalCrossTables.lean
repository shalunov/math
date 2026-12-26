import IU311InternalRoleCodec

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3300000
set_option maxRecDepth 9900

variable {Γ : Type u} {A : Ctx M Γ}

theorem dSideAll {a b c d f L e g R p : Γ → M.obj} (ha : V A a) (hb : V A b)
    (hc : V A c) (hd : V A d) (hf : V A f) (hL : V A L) (he : V A e) (hg : V A g)
    (hR : V A R) (hp : V A p) :
    D A (fun t => Side M (a t) (b t) (c t) (d t) (f t) (L t) (e t) (g t) (R t) (p t)) := by
  unfold Side
  let la := vLabels hd (vPlace hd ha hf hp) hL
  let lb := vLabels he (vPlace he hb hg hp) hR
  let lc := vLabels he (vPlace he hc hg hp) hR
  apply D.all
  let w := V.last A
  exact (w.mem la.up).imp ((w.mem lb.up).imp (w.mem lc.up))

theorem vBadCrossAll {q a b c d f L e g R : Γ → M.obj} (hq : V A q) (ha : V A a) (hb : V A b)
    (hc : V A c) (hd : V A d) (hf : V A f) (hL : V A L) (he : V A e) (hg : V A g) (hR : V A R) :
    V A (fun t => BadCross M (q t) (a t) (b t) (c t) (d t) (f t) (L t) (e t) (g t) (R t)) := by
  unfold BadCross Cross
  apply vCut (vBoards hq)
  exact ((dSideAll ha.up hb.up hc.up hd.up hf.up hL.up he.up hg.up hR.up (V.last A)).and
    (dSideAll hb.up ha.up hc.up he.up hg.up hR.up hd.up hf.up hL.up (V.last A))).neg

def PatternCrossTarget (M : Model.{u}) (I ar Ops : M.obj) (n xq yq u v : N M) (x : M.obj) :=
  let a := roleDomain M n u
  let b := roleDomain M n v
  let c := commonRoles M a b
  let d := patternDomain M xq
  let e := patternDomain M yq
  let f := roleLocations M n u d (patternNumber M xq)
  let g := roleLocations M n v e (patternNumber M yq)
  Locations M n.v a d f → Locations M n.v b e g →
    ∀ i, M.mem i I → read M ar i = (lo xq).v → ∀ j, M.mem j I → read M ar j = (lo yq).v →
      ¬ M.mem x (BadCross M n.v a b c d f (listAtPattern M ar Ops xq i)
        e g (listAtPattern M ar Ops yq j))

theorem dPatternCrossTarget {I ar Ops : M.obj} {n xq yq u v : Γ → N M} {x : Γ → M.obj}
    (hn : Num A n) (hxq : Num A xq) (hyq : Num A yq) (hu : Num A u) (hv : Num A v) (hx : V A x) :
    D A (fun t => PatternCrossTarget M I ar Ops (n t) (xq t) (yq t) (u t) (v t) (x t)) := by
  unfold PatternCrossTarget
  let a := vRoleDomain hn hu
  let b := vRoleDomain hn hv
  let c := vCommonRoles a b
  let d := vPatternDomain hxq
  let e := vPatternDomain hyq
  let f := vRoleLocations hn hu d (vPatternNumber hxq)
  let g := vRoleLocations hn hv e (vPatternNumber hyq)
  apply D.imp (dLocations hn.v a d f)
  apply D.imp (dLocations hn.v b e g)
  apply D.all
  let i := V.last A
  apply D.imp (i.mem (V.const I))
  apply D.imp (((V.const ar).rd i).eq hxq.up.lo.v)
  apply D.all
  let j := V.last A.up
  apply D.imp (j.mem (V.const I))
  apply D.imp (((V.const ar).rd j).eq hyq.up.up.lo.v)
  exact (hx.up.up.mem
    (vBadCrossAll hn.v.up.up a.up.up b.up.up c.up.up d.up.up f.up.up (vListAtPattern hxq.up.up i.up)
      e.up.up g.up.up (vListAtPattern hyq.up.up j))).neg

def numeralNumber (M : Model.{u}) (n : N M) := tab M n.v (fun i => i)

theorem vNumeralNumber {n : Γ → N M} (hn : Num A n) : V A (fun i => numeralNumber M (n i)) :=
  vTab hn.v (V.last A)

theorem numeralNumber_spec (n : N M) :
    Injects M n.v (numeralNumber M n) ∧ ∀ i, M.mem i n.v → M.mem (read M (numeralNumber M n) i) M.omega := by
  have e := (tab_spec n.v (V.root M)).2
  refine ⟨fun i j hi hj eq => ?_,fun i hi => ?_⟩
  · unfold numeralNumber at eq
    rwa [e _ hi,e _ hj] at eq
  · unfold numeralNumber
    rw [e _ hi]
    exact bounded_nat _ _ hi

theorem pattern_cross_residual {I ar Ops : M.obj} (ad : AD M) (fam : Family M I ar Ops (Xh M))
    (n xq yq u v : N M) :
    Residual M n.v M.empty (PatternCrossTarget M I ar Ops n xq yq u v) := by
  let a := roleDomain M n u
  let b := roleDomain M n v
  let c := commonRoles M a b
  let d := patternDomain M xq
  let e := patternDomain M yq
  let f := roleLocations M n u d (patternNumber M xq)
  let g := roleLocations M n v e (patternNumber M yq)
  let hx (i : M.obj) := listAtPattern M ar Ops xq i
  let hy (j : M.obj) := listAtPattern M ar Ops yq j
  by_cases lc : Locations M n.v a d f
  · by_cases rc : Locations M n.v b e g
    · let T (i j : M.obj) := if read M ar i = (lo xq).v ∧ read M ar j = (lo yq).v then
        BadCross M n.v a b c d f (hx i) e g (hy j) else M.empty
      have vt {Ξ : Type u} {B : Ctx M Ξ} {i j : Ξ → M.obj} (hi : V B i) (hj : V B j) :
          V B (fun s => T (i s) (j s)) := by
        unfold T
        apply V.ite
          ((((V.const ar).rd hi).eq (V.const (lo xq).v)).and (((V.const ar).rd hj).eq (V.const (lo yq).v)))
        · exact vBadCrossAll (V.const _) (V.const _) (V.const _) (V.const _) (V.const _) (V.const _)
            (vListAtPattern (Num.const _) hi) (V.const _) (V.const _) (vListAtPattern (Num.const _) hj)
        · exact V.const _
      have per (i j) (hi : M.mem i I) (hj : M.mem j I) :
          Residual M n.v M.empty (fun x => ¬ M.mem x (T i j)) := by
        unfold T
        split
        · rename_i e'
          have s₁ : Streams M d (patternLayout M xq) := Streams.of_AD ad
            ⟨_,(canonicalNumber_spec (fun c hc => ((decodeShapeFamily_iff (lo xq) (IU823FO.hi xq) c).mp hc).1)).1,
              (pattern_numbered xq).1,(pattern_numbered xq).2⟩ (pattern_rich xq)
          have s₂ : Streams M e (patternLayout M yq) := Streams.of_AD ad
            ⟨_,(canonicalNumber_spec (fun c hc => ((decodeShapeFamily_iff (lo yq) (IU823FO.hi yq) c).mp hc).1)).1,
              (pattern_numbered yq).1,(pattern_numbered yq).2⟩ (pattern_rich yq)
          exact complete_internal_cross ad (numeralNumber_spec n).1 (numeralNumber_spec n).2
            ⟨listAtPattern_valid fam xq i hi,_,_,_,s₁,listAtPattern_matches e'.1⟩
            ⟨listAtPattern_valid fam yq j hj,_,_,_,s₂,listAtPattern_matches e'.2⟩ lc rc (commonRoles_exact a b)
        · exact plain fun _ _ h => (M.empty_spec _ h).elim
      have unite := internal_Unite (I:=I) ad (numeralNumber_spec n).1 (numeralNumber_spec n).2
      let wide (i : M.obj) := cut M (Boards M n.v) (fun x => ∃ j, M.mem j I ∧ M.mem x (T i j))
      have wideD : V (base M) wide :=
        vCut (V.const _) (.ex (((V.last (base M).up).mem (V.const I)).and
          ((V.last (base M)).up.mem (vt (V.root M).up.up (V.last (base M).up)))))
      have wide_iff (i x : M.obj) (hx : ArrayOn M n.v x) :
          M.mem x (wide i) ↔ ∃ j, M.mem j I ∧ M.mem x (T i j) :=
        (mem_cut _ (.ex (((V.last (base M)).mem (V.const I)).and
          ((V.root M).up.mem (vt (V.const i) (V.last (base M)))))) _).trans
          (and_iff_right ((mem_boards _ _).mpr hx))
      have res (i) (hi : M.mem i I) : Residual M n.v M.empty (fun x => ¬ M.mem x (wide i)) := by
        have h := unite_intrinsic fam.1 unite (T i) (vt (V.const i) (V.root M)) (fun j hj => per i j hi hj)
        exact h.mono fun x hx h' w => by
          obtain ⟨j,hj,hit⟩ := (wide_iff i x hx.1).mp w
          exact h' j hj hit
      refine (unite_intrinsic fam.1 unite wide wideD res).mono fun x hx' clean _ _ i hi r₁ j hj r₂ bad => ?_
      exact clean i hi ((wide_iff i x hx'.1).mpr ⟨j,hj,by unfold T; rw [ite_eq_left ⟨r₁,r₂⟩]; exact bad⟩)
    · exact plain fun _ _ _ e => (rc e).elim
  · exact plain fun _ _ e => (lc e).elim

end IU311Internal

#print axioms IU311Internal.pattern_cross_residual

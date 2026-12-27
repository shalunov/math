import IU222Products
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P Q R : Real M → Prop} {a b k : N M}

/-- Strict rational test for the ratio of two event masses. The
denominator event contains the numerator event in conditional uses.
Null cells have no strictly positive reading. -/
def ratio (P Q : Real M → Prop) (a b : N M) :=
  ∃ k, weighted a (S (units Q k)) < weighted b (units P k)

/-- Rational tests for products, using the lower and upper ends of
the two nested interval representations at the same internal stage. -/
def productCut (P Q R T : Real M → Prop) (a b : N M) :=
  ∃ k, weighted (weighted a (S (units Q k))) (S (units T k)) <
    weighted (weighted b (units P k)) (units R k)

theorem ratioD {P Q : Γ → Real M → Prop} {a b : Γ → N M} (v : Num A a) (u : Num A b)
    (p : D A.up.up.up.up (fun t => P t.1.1.1.1 (view M t.2)))
    (q : D A.up.up.up.up (fun t => Q t.1.1.1.1 (view M t.2))) :
    D A (fun z => ratio (P z) (Q z) (a z) (b z)) := by
  apply D.exN
  let k := Num.norm (V.last A)
  exact (weightedD v.up (unitsD (P:=fun z => Q z.1) k q).s).lt
    (weightedD u.up (unitsD (P:=fun z => P z.1) k p))

theorem ratio_unit (p : Region M P) (q : Region M Q) (sub : ∀ r, P r → Q r)
    (h : ratio P Q a b) : a < b := by
  obtain ⟨k,v⟩ := h
  apply (split_lt _ _).resolve_right
  intro z
  exact nlt (ll (wt_monoR _ (ll (units_mono p q sub k) (.inr (next _)))) (wt_monoL _ z)) v

theorem ratio_null (p : Region M P) (h : Vanishes P) : ¬ ratio P Q a b := by
  rintro ⟨k,v⟩
  rw [(units_null p).mp h,weighted_zero] at v
  exact lt0 _ v

theorem ratio_positive (p : Region M P) (Q : Real M → Prop) :
    ratio P Q 0 1 ↔ ¬Vanishes P := by
  refine ⟨fun e v => ratio_null p v e,fun e => ?_⟩
  obtain ⟨k,h⟩ := not_forall.mp (mt (units_null p).mpr e)
  refine ⟨k,?_⟩
  rw [wt_zero,wt_comm,wt_one]
  exact (zle _).resolve_left (Ne.symm h)

theorem ratio_later (p : Region M P) (q : Region M Q)
    (h : weighted a (S (units Q k)) < weighted b (units P k)) (m : N M) :
    weighted a (S (units Q (plus k m))) < weighted b (units P (plus k m)) := by
  have l := wt_monoR a (Sle.mpr (units_refine q k m).2)
  have u := wt_monoR b (units_refine p k m).1
  rw [wt_stretch] at l u
  exact llt l (tll (stretch_lt m h) u)

theorem units_grow (p : Region M P) (v : ¬Vanishes P) (k i : N M) :
    ∃ j, i < units P (plus k j) := by
  obtain ⟨m,h⟩ := not_forall.mp (mt (units_null p).mpr v)
  have u : 0 < units P m := (zle _).resolve_left (Ne.symm h)
  have y (w : N M) : S w ≤ stretch (units P m) w := by
    apply D.ind (r:=fun n => S n ≤ stretch (units P m) n) _ _ _ w
    · let j := Num.norm (V.root M)
      exact j.s.le (stretchD (Num.const _) j)
    · rw [stretch_zero]; exact Sle.mpr u
    intro j t; rw [stretch_s]
    have l := monoL (stretch (units P m) j) t
    have b := strictR (S j) (llt (zle j) (Sle.mp t))
    rw [p0] at b
    exact Sle.mpr (tll b l)
  refine ⟨plus m i,?_⟩
  rw [← add_assoc,comm k m,add_assoc]
  exact tll (llt (leQ _ _) (Sle.mp (y _))) (units_refine p _ _).1

theorem product_chain (p : Region M P) (q : Region M Q) (r : Region M R)
    (sub : ∀ t, P t → Q t) (a b : N M) :
    productCut Q R P Q a b ↔ ratio P R a b := by
  constructor
  · rintro ⟨k,h⟩
    rw [wt_swap b] at h
    exact ⟨k,(split_lt _ _).resolve_right (fun v => nlt
      (ll (wt_monoL _ v) (wt_monoR _ (.inr (next _)))) h)⟩
  rintro ⟨k,h⟩
  have v : ¬Vanishes Q := fun z => ratio_null p (fun j => (z j).sub sub)
    (P:=P) (Q:=R) (a:=a) (b:=b) ⟨k,h⟩
  let x := weighted a (S (units R k))
  let y := weighted b (units P k)
  obtain ⟨m,t⟩ := units_grow q v k x
  let w := units Q (plus k m)
  have u : weighted x (S w) < weighted y w := by
    rw [weighted_s]
    have z := wt_monoL w (Sle.mpr h)
    rw [wt_s] at z
    exact tll (strictR _ t) z
  have l := wt_monoR a (Sle.mpr (units_refine r k m).2)
  have e := wt_monoR b (units_refine p k m).1
  rw [wt_stretch] at l e
  refine ⟨plus k m,?_⟩
  rw [wt_swap b]
  apply llt (wt_monoL _ l)
  apply tll _ (wt_monoL _ e)
  rw [wt_scale,wt_scale]
  exact stretch_lt _ u

end IU222FO.Decode

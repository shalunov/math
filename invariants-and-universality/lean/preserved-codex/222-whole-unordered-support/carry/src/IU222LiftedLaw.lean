import IU222MassTransport
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {G : M.obj} {x C E : Real M} {n k a b : N M} {f : Fn M}
variable {P Q : Real M → Prop} {r s : Real M}

def lifted (k : N M) (f : Fn M) (G : M.obj) (n a : N M) (r : Real M) :=
  install (f (liftLabel G n a (label k f r) (residual k r))) (act a (residual k r))

theorem liftedD (h : Chart k f) (G : M.obj) (n : N M) :
    Signals M (lifted k f G n) :=
  fun i r => installD ((FnV.fixed h.1).call (liftD _ _ i (labelD h r) (residualD k r)))
    (acts i (residualD k r))

theorem lift_fields (o : Obstruction x n G C E) (h : Chart k f) (l : n ≤ pow k)
    (u : Domain k f n E r) (a : N M) :
    let s := lifted k f G n a r
    label k f s = liftLabel G n a (label k f r) (residual k r) ∧
    residual k s = act a (residual k r) ∧ Domain k f n E s := by
  have z := ((label_bijection o u.2 a).1 _ u.1).1
  obtain ⟨y,v⟩ := chart_install h (tll z l) (act a (residual k r))
  refine ⟨y,v,?_⟩
  unfold Domain lifted
  rw [y,v]
  exact ⟨z,clear_step acts u.2 a⟩

theorem lift_back (o : Obstruction x n G C E) (h : Chart k f) (l : n ≤ pow k)
    (u : Domain k f n E r) (e : ∀ t, act b (act a t) = t) :
    lifted k f G n b (lifted k f G n a r) = r := by
  obtain ⟨y,v,_⟩ := lift_fields o h l u a
  rw [lifted,y,v,liftLabel,e,liftLabel,
    inverse_match o (safe_edge x u.2 a).1 u.1,chart_round h]

theorem lifted_lower (ad : AD M) (o : Obstruction x n G C E) (h : Chart k f)
    (l : n ≤ pow k) (p : Region M P) (q : Region M Q)
    (sub : ∀ r, P r → Domain k f n E r) (maps : ∀ r, P r → Q (lifted k f G n a r))
    (j : N M) : units P j ≤ S (S (S (S (units Q j)))) := by
  let Y := lifted k f G n a
  have y : SignalD M Y := fun r => liftedD h G n (Num.const _) r
  obtain ⟨b,e,_⟩ := act_reverse a
  have inj (r s) (u : P r) (v : P s) (eq : Y r = Y s) : r = s :=
    (lift_back o h l (sub r u) e).symm.trans
      ((congrArg (lifted k f G n b) eq).trans (lift_back o h l (sub s v) e))
  obtain ⟨t,z⟩ := prefix_table ad p y (J:=label k f) (fun r => labelD h r)
    (fun r s u v g => congrArg _ (inj r s u v g)) j
  let B := fun r => P r ∧ Lookup t (Y r) = label k f r
  have d : Region M B := fun r => (p r).and ((lookupD (Num.const _) (y r)).eq (labelD h r))
  have g := units_loss p d
    (R:=fun r => P r ∧ ¬ Lookup t (Y r) = label k f r)
    (fun r => (p r).and ((lookupD (Num.const _) (y r)).eq (labelD h r)).neg)
    (fun r u => if q : Lookup t (Y r) = label k f r then .inl ⟨u,q⟩ else .inr ⟨u,q⟩) z
  apply ll g
  apply monoS; apply monoS
  apply mass_bound ad d q y (fun r v => maps _ v.1)
  intro u
  obtain ⟨m,v,c⟩ := act_levels a (plus (lo t) u)
  refine ⟨plus k m,ll (leQ _ _) (ll v (leQ _ _)),?_⟩
  rintro r s ⟨r₀,r₁⟩ ⟨s₀,s₁⟩ eq
  have z := ((agree_chart h m _ _).mp eq).2
  unfold Y at z
  rw [(lift_fields o h l (sub _ r₀) a).2.1,(lift_fields o h l (sub _ s₀) a).2.1] at z
  apply (agree_chart h _ _ _).mpr
  refine ⟨r₁.symm.trans (Eq.trans ?_ s₁),(c _ _).mp z⟩
  exact congrArg (look (hi t)) (cyl_eq (eq.mono (ll (leP _ _) (ll v (leQ _ _)))))

theorem lift_measure_le (ad : AD M) (o : Obstruction x n G C E) (h : Chart k f)
    (l : n ≤ pow k) (p : Region M P) (q : Region M Q)
    (sub : ∀ r, P r → Domain k f n E r) (maps : ∀ r, P r → Q (lifted k f G n a r))
    (j : N M) : units P j ≤ S (units Q j) := by
  let m : N M := S (S 0)
  have z := ll (units_refine p j m).1 (lifted_lower ad o h l p q sub maps _)
  have v := (units_refine q j m).2
  apply (total _ _).resolve_right
  intro bad
  have e := ll (stretch_mono m (Sle.mpr bad)) z
  have t (i : N M) : stretch (S i) m = S (S (S (S (stretch i m)))) := by
    simp only [m,stretch_s,stretch_zero,sp,ps]
  rw [t] at e
  exact nlt e (ss.mpr (ss.mpr (ss.mpr (ss.mpr v))))

/-- Equality of the tagged masses at arbitrarily fine scale, with a
one-unit rounding interval. The test can depend on the entire sample. -/
theorem lifted_law (ad : AD M) (o : Obstruction x n G C E) (h : Chart k f)
    (l : n ≤ pow k) (p : Region M P) (a : N M) :
    Adjacent (units (fun r => Domain k f n E r ∧ P (lifted k f G n a r)))
      (units (fun r => Domain k f n E r ∧ P r)) := by
  have d : Region M (Domain k f n E) := domainD h n E
  have u : Region M (fun r => Domain k f n E r ∧ P (lifted k f G n a r)) :=
    fun r => (d r).and (p (liftedD h _ _ (Num.const _) r))
  have v : Region M (fun r => Domain k f n E r ∧ P r) := fun r => (d r).and (p r)
  obtain ⟨b,_,e⟩ := act_reverse a
  intro j
  exact ⟨lift_measure_le ad o h l u v (fun _ => And.left)
      (a:=a) (fun r z => ⟨(lift_fields o h l z.1 a).2.2,z.2⟩) j,
    lift_measure_le ad o h l v u (fun _ => And.left)
      (a:=b) (fun r z => ⟨(lift_fields o h l z.1 b).2.2,by
        rw [lift_back o h l z.1 e]; exact z.2⟩) j⟩

end IU222FO.Decode

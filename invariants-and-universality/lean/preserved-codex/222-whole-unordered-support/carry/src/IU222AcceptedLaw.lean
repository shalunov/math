import IU222LateLabels
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {G : M.obj} {T : N M → Real M → N M} {x C E : Real M}
  {k n : N M} {f : Fn M} {P : Real M → Prop}

theorem accepted_local (k n : N M) (f : Fn M) :
    Local k (fun r => label k f r < n) := by
  intro r s g h
  unfold label; rw [← cyl_eq g]; exact h

theorem domain_cylinder (ad : AD M) (h : Chart k f) (l : n ≤ pow k) (u : AE M (Safe E))
    (p : Region M P) (m : N M) (d : Local m P) :
    let Q := fun r => Domain k f n E r ∧ P (residual k r)
    units Q (plus k m) ≤ weighted (size P m) n ∧
    weighted (size P m) n ≤ S (units Q (plus k m)) := by
  intro Q
  have v : Region M (Accept k f n P) :=
    fun r => ((labelD h r).lt (Num.const _)).and (p (residualD k r))
  have j : Local (plus k m) (Accept k f n P) := by
    intro r s e y
    obtain ⟨a,b⟩ := (agree_chart h m _ _).mp e
    exact ⟨a ▸ y.1,d _ _ b y.2⟩
  have q : Region M Q := fun r => (domainD h n E r).and (p (residualD k r))
  have z : Region M (fun r => ¬Safe E (residual k r)) :=
    fun r => (clearD acts E (residualD k r)).neg
  have w : Inside (plus k) := graph_exists ((Num.const _).add (Num.norm (V.root M)))
  have e := reindex_ae w (fun _ _ t => cancel t) u
  have g : MassLE (Accept k f n P) Q 1 1 := by
    apply massLE_of_error v q (S 1)
    intro i
    rw [wt_comm 1,wt_comm 1,wt_one,wt_one]
    apply units_sub_error (Q:=fun r => ¬Safe E (residual k r)) v q z
    · exact (raw_law (P:=fun r => Safe E (residual k r)) ad (fun r => clearD acts E (residualD k r))).mp e i
    intro r t
    by_cases a : Safe E (residual k r)
    · exact .inl ⟨⟨t.1,a⟩,t.2⟩
    exact .inr a
  have r := massLE_def.mp g (plus k m)
  rw [wt_comm 1,wt_comm 1,wt_one,wt_one] at r
  rw [← accepted_size h p m l,← units_local v j]
  exact ⟨units_mono q v (fun _ a => ⟨a.1.1,a.2⟩) _,r⟩

theorem domain_normalizer (ad : AD M) (h : Chart k f) (l : n ≤ pow k)
    (u : AE M (Safe E)) (m : N M) :
    units (Domain k f n E) (plus k m) ≤ stretch n m ∧
    stretch n m ≤ S (units (Domain k f n E) (plus k m)) := by
  have g := domain_cylinder ad h l u (P:=fun _ => True) (fun r => sureD r) m
    (fun _ _ _ => id)
  simp only [and_true,size_all,wt_comm (pow m),wt_pow] at g
  exact g

theorem domain_positive (ad : AD M) (o : Obstruction x n G C E) (h : Chart k f)
    (l : n ≤ pow k) : ¬Vanishes (Domain k f n E) := by
  intro z
  have w := (domain_normalizer ad h l (safe_code ad o.small).1 (S 0)).2
  rw [(units_null (domainD h n E)).mp z,stretch_s,stretch_zero] at w
  have e := strictR n o.positive
  rw [p0] at e
  exact nlt (ll w (Sle.mpr o.positive)) e

theorem observed_lift (o : Obstruction x n G C E) (h : Chart k f) (l : n ≤ pow k)
    (T : N M → Real M → N M) (a : N M) (r : Real M) (u : Domain k f n E r) :
    observe k f (shifted G n a T) r =
      observe k f (received G T) (lifted k f G n a r) := by
  obtain ⟨i,g,_⟩ := lift_fields o h l u a
  unfold observe; rw [i,g]; rfl

end IU222FO.Decode

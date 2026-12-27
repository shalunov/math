import IU222UnitBounds
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P Q R : Real M → Prop} {k n : N M}

theorem units_loss (p : Region M P) (q : Region M Q) (e : Region M R)
    (v : ∀ x, P x → Q x ∨ R x) (a : Thin R k) : units P k ≤ S (S (units Q k)) := by
  have b := tll (units_upper q e p v k) (monoR _ (monoS (thin_units e a)))
  rw [ps,show (1 : N M) = S 0 from rfl,ps,p0] at b
  exact ltS.mp b

theorem approx_local (ad : AD M) (p : Region M P) (k : N M) :
    ∃ (m : N M) (B : Real M), Thin (fun r => ¬(P r ↔ stage B 0 m r)) k := by
  obtain ⟨H,m,t⟩ := word_tests (F:=fun _ => P) ad (fun _ x => p x) 0 k
  exact ⟨m,entry M H (cp 0 0),t.sub fun _ h => ⟨_,(level_zero _).mpr rfl,h⟩⟩

theorem units_lower (ad : AD M) (p : Region M P) (q : Region M Q) (d : Region M R)
    (dis : ∀ r, P r → Q r → False) (a : ∀ r, P r ∨ Q r → R r) (k : N M) :
    plus (units P k) (units Q k) ≤ S (S (S (S (units R k)))) := by
  obtain ⟨m,B,h⟩ := approx_local ad p k
  let A := stage B 0 m
  let D := fun r => ¬(P r ↔ A r)
  let Y := fun r => P r ∧ A r
  let Z := fun r => Q r ∧ ¬A r
  have b : Region M A := stageR _ _ _
  have e : Region M D := fun r => ((p r).iff (b r)).neg
  have y : Region M Y := fun r => (p r).and (b r)
  have z : Region M Z := fun r => (q r).and (b r).neg
  have v : Region M (fun r => Y r ∨ Z r) := fun r => (y r).or (z r)
  have l := units_loss p y e (fun r u => by
    by_cases f : A r
    · exact .inl ⟨u,f⟩
    exact .inr (fun g => f (g.mp u))) h
  have w := units_loss q z e (fun r u => by
    by_cases f : A r
    · exact .inr (fun g => dis r (g.mpr f) u)
    exact .inl ⟨u,f⟩) h
  have j := units_separate y z b v (stageL _ _ _) (fun _ => And.right)
    (fun _ => And.right) k
  have u := ll j (units_mono v d (fun r t => a r (t.imp And.left And.left)) k)
  apply ll (sum_mono l w)
  rw [ps,ps,sp,sp]
  exact monoS (monoS (monoS (monoS u)))

/-- A probability cut is represented by nested dyadic intervals with
vanishing width. Equality is tested at every internal precision. -/
def Adjacent (f g : Fn M) := ∀ k, f k ≤ S (g k) ∧ g k ≤ S (f k)

theorem units_add (ad : AD M) (p : Region M P) (q : Region M Q) (d : Region M R)
    (dis : ∀ r, P r → Q r → False) (a : ∀ r, R r ↔ P r ∨ Q r) :
    Adjacent (units R) (fun k => plus (units P k) (units Q k)) := by
  intro k
  have u := units_upper p q d (fun r => (a r).mp) k
  rw [ps,sp] at u
  refine ⟨ltS.mp u,?_⟩
  let j : N M := S (S 0)
  have v := units_lower ad p q d dis (fun r => (a r).mpr) (plus k j)
  have t := sum_mono (units_refine p k j).1 (units_refine q k j).1
  rw [← stretch_add] at t
  have l := (units_refine d k j).2
  apply (total _ _).resolve_right
  intro bad
  have w := ll (stretch_mono j (Sle.mpr bad)) (ll t v)
  have eq (i : N M) : stretch (S i) j = S (S (S (S (stretch i j)))) := by
    simp only [j,stretch_s,stretch_zero,sp,ps]
  rw [eq] at w
  exact nlt w (ss.mpr (ss.mpr (ss.mpr (ss.mpr l))))

end IU222FO.Decode

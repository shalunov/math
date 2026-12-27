import IU222CommonBound
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {G : M.obj} {x C E r s : Real M} {f g : Fn M} {T : N M → Real M → N M}
    {n k a b d j i u o : N M}

def moveDigit (a o d j u : N M) (r : Real M) :=
  digitWord o d j (act a (candidate r o d j u))

theorem moveDigitD (o d : N M) {a j u : Γ → N M} {r : Γ → Real M}
    (l : Num A a) (m : Num A j) (v : Num A u) (z : RV A r) :
    Num A (fun t => moveDigit (a t) o d (j t) (u t) (r t)) :=
  cylD (lettersD (Num.const _) (Num.const _) m
    (acts l (installD (cylD z (baseD (Num.const _) (Num.const _) m)) (unwordD v)))) (Num.const _)

theorem moved_level (a o d j u : N M) (r : Real M) :
    Level d (moveDigit a o d j u r) := ⟨_,rfl⟩

theorem move_at (h : AtLevel (act a) (baseAt o d j))
    (q : AtLevel (act a) (baseAt o d (S j))) (v : Agree s r (baseAt o d j)) :
    moveDigit a o d j (digitWord o d j s) r = digitWord o d j (act a s) := by
  let u := digitWord o d j s
  have g : Agree (candidate r o d j u) s (baseAt o d j) :=
    fun i l => (candidate_head r o d j u i l).trans (v i l).symm
  exact (digit_eq ((h _ _).mpr g)).mpr ((q _ _).mpr
    ((digit_eq g).mp (candidate_digit r o j (show Level d u from ⟨_,rfl⟩))))

theorem move_inverse (h : AtLevel (act a) (baseAt o d j))
    (p : AtLevel (act b) (baseAt o d j)) (q : AtLevel (act b) (baseAt o d (S j)))
    (z : ∀ s, act b (act a s) = s) (v : Level d u) (r : Real M) :
    moveDigit b o d j (moveDigit a o d j u r) (act a r) = u := by
  unfold moveDigit at *
  have e := move_at p q ((h _ _).mpr (candidate_head r o d j u))
  rw [z,candidate_digit _ _ _ v] at e
  exact e

theorem move_difference {p q : N M} (h : p < d) (l : q < d) (o e j : N M)
    (r : Real M) (u : N M) (g : i < d) :
    let a := commandAt o d p q e
    let s := candidate r o d j u
    let t := candidate (act a r) o d j (moveDigit a o d j u r)
    diffAt o d j i t (act a r) = modTwo p q (fun z => diffAt o d j z s r) i := by
  intro a s t
  have y : act a = shear o d p q e := act_shear h l _ _
  have m := candidate_head r o d j u
  have c : Agree (act a s) (act a r) (baseAt o d j) := by
    rw [y]; exact shear_move h l m _
  have z : Agree t (act a s) (baseAt o d j) :=
    fun b w => (candidate_head _ _ _ _ _ b w).trans (c b w).symm
  have k := (digit_eq z).mp (candidate_digit _ _ _ (moved_level a o d j u r))
  have f : site o d j i < baseAt o d (S j) := by rw [base_s]; exact strictR _ g
  rw [diffAt,k _ f,y]
  exact shear_difference h l m _ g

theorem rank_transport (ad : AD M) (z : Obstruction x n G C E) (h : Chart k f)
    (l : n ≤ pow k) (t : Indices M T) (p : AtLevel (act a) (baseAt o d j))
    (q : AtLevel (act a) (baseAt o d (S j))) (v : Domain k f n E r) (y : Level d u) (b : N M) :
    digitScore (Domain k f n E) (residual k) (observe k f (shifted G n a T)) o d b j u r =
    digitScore (Domain k f n E) (residual k) (observe k f (received G T)) o d b j
      (moveDigit a o d j u (residual k r)) (lifted k f G n a r) := by
  have e := transported_reading ad z h l t p q r (candidate (residual k r) o d j u) v
  dsimp only at e
  rw [candidate_read _ _ _ _ _ y,BranchCut,cyl_eq ((p _ _).mpr
    (candidate_head (residual k r) o d j u)),← (lift_fields z h l v a).2.1] at e
  exact congrArg (fun F => cutIndex F b) e

end IU222FO.Decode

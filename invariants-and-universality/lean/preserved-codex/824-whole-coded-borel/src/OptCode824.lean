import OptWalk824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU824Pick
open Classical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {x y : Γ → Real M}

open IU8111DC IU8111DC.Project
variable {G : M.obj} {r a b : Real M} {k w : N M}

def robust (G : M.obj) (a : Real M) (i : N M) :=
  ∃ n, ∀ b, Agree a b n → walk G b i = walk G a i

theorem robustD (G : M.obj) (a : Real M) (u : Num A i) :
    D A (fun t => robust G a (i t)) := by
  apply D.exN
  apply allR
  let y := RV.view (V.last A.up)
  exact (agreeD (RV.const a) y (Num.norm (V.last A)).up).imp
    ((walkD G y u.up.up).eq (walkD G (RV.const a) u.up.up))

theorem follows (e : hull G (nilW M) a)
    (g : ∀ w, hull G w a → nextOpen r G w a) (n : N M) :
    hull G (walk G a n) a ∧ robust G a n := by
  apply D.ind (r:=fun i => hull G (walk G a i) a ∧ robust G a i) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (hullD G (walkD G (RV.const a) i) (RV.const a)).and (robustD G a i)
  · exact ⟨(begin_walk G a).symm ▸ e,0,fun _ _ =>
      (begin_walk _ _).trans (begin_walk _ _).symm⟩
  rintro i ⟨h,m,l⟩
  obtain ⟨t,k,u⟩ := take_offer (g _ h).2
  refine ⟨by rw [step_walk]; exact t,plus m k,?_⟩
  intro b p
  rw [step_walk,step_walk,l b (p.mono (leP _ _)),u b (p.mono (leQ _ _))]

def trueNear (G : M.obj) (i : N M) (a : Real M) :=
  ∃ n, ∀ b, Agree a b n → bit (answer (traceDigits G b)) i = 1

theorem trueD (G : M.obj) : ChoiceDef M (trueNear G) := by
  intro Γ A i x u v
  apply D.exN
  apply allR
  let y := RV.view (V.last A.up)
  exact (agreeD v.up.up y (Num.norm (V.last A)).up).imp
    ((bitD (answerD (traceD G y)) u.up.up).eq (Num.const 1))

theorem bit_opens (G : M.obj) : ∃ U : Real M, ∀ i a, OpenAt U i a ↔ trueNear G i a := by
  apply open_code (trueD G)
  rintro _ a ⟨n,t⟩
  exact ⟨n,fun b p => ⟨n,fun c q => t c (fun i u => (p _ u).trans (q _ u))⟩⟩

theorem correct_near (e : hull G (nilW M) a)
    (g : ∀ w, hull G w a → nextOpen r G w a) :
    path r a (traceDigits G a) ∧ ∀ i, trueNear G i a ↔ bit (answer (traceDigits G a)) i = 1 := by
  constructor
  · intro n
    rw [tracePrefix]
    exact (g _ (follows e g n).1).1
  intro i
  constructor
  · exact fun ⟨_,p⟩ => p a (fun _ _ => rfl)
  intro t
  obtain ⟨n,b⟩ := (follows e g (S i)).2
  refine ⟨n,fun x u => ?_⟩
  have j := b x u
  rw [← tracePrefix,← tracePrefix] at j
  have h := (tab_prefix (traceIn G x) (traceIn G a)).mp j i (next _)
  rw [Project.answer,(IU8111DC.right_in (IU8111DC.left_in (traceIn G x))).bit_tape,rightSeq,leftSeq,h]
  rw [Project.answer,(IU8111DC.right_in (IU8111DC.left_in (traceIn G a))).bit_tape] at t
  exact t
end IU824Pick

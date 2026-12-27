import IU222SupportCut
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Switch
set_option maxHeartbeats 8000000
variable {T L : N M → Real M → N M} {f g : Fn M} {k n b d i j p q a : N M}
    {G : M.obj} {x C E r s u v w : Real M} {P Q : Real M → Prop}
    {Y Z F : Real M → Real M}

structure Symmetry (x : Real M) (F : Real M → Real M) : Prop where
  coded : SignalD M F
  levels : ∀ m, AtLevel F m
  invol : ∀ r, F (F r) = r
  degree_eq : ∀ r, degree (join x r) = degree (join x (F r))

theorem Symmetry.safe (y : Symmetry x F) (ad : AD M) (o : Obstruction x n G C E) :
    AE M (fun r => Safe E (F r)) := by
  have t : Region M (Safe E) := clearD acts E
  apply (raw_law ad (P:=fun r => Safe E (F r)) (fun r => t (y.coded r))).mpr
  exact fun _ => cofinal_thin (P:=fun x => ¬ Safe E x) (g:=F) (fun m => ⟨m,refl _,y.levels m⟩) y.coded
    ((raw_law ad t).mp (safe_code ad o.small).1 _)

theorem Symmetry.edge (y : Symmetry x F) (h : Safe E r) (l : Safe E (F r)) :
    Edge x E r (F r) := ⟨clear_good acts h,clear_good acts l,y.degree_eq _⟩

def nextObs (G : M.obj) (n : N M) (E : Real M) (T : N M → Real M → N M)
    (F : Real M → Real M) (i : N M) (r : Real M) :=
  if Safe E (F r) then received G T (mate G n r (F r) i) (F r) else received G T i r

theorem nextObsD (G : M.obj) (n : N M) (E : Real M) (t : Indices M T) (z : SignalD M F) :
    Signals M (nextObs G n E T F) := by
  intro Γ A i r l u
  unfold nextObs RV
  simp only [apply_ite Real.v]
  exact V.ite (clearD acts E (z u))
    (receivedD G t (mateD G n u (z u) l) (z u)).v (receivedD G t l u).v

theorem observation_change (y : Symmetry x F) (o : Obstruction x n G C E) (h : Chart k f)
    (t : Indices M T) :
    ChangeData (Domain k f n E) (residual k) (observe k f (received G T))
      (observe k f (nextObs G n E T F)) := by
  refine ⟨domainD h n E,residualD k,observeD h (receivedD G t),
    observeD h (nextObsD G n E t y.coded),
    recover_sample h (fun _ v _ _ a b => obs_recovers o v a b),recover_sample h ?_,?_⟩
  · intro r v i j a b q
    by_cases l : Safe E (F r)
    · simp only [nextObs,ite_eq_left l] at q
      have e := y.edge v l
      have z := obs_recovers o l (matching o e a).1 (matching o e b).1 q
      exact (inverse_match o e a).symm.trans
        ((congrArg (mate G n (F r) r) z).trans (inverse_match o e b))
    simp only [nextObs,ite_eq_right l] at q
    exact obs_recovers o v a b q
  intro r u
  unfold observe nextObs
  by_cases l : Safe E (F (residual k r))
  · rw [ite_eq_left l,obs_degree,obs_degree]
    exact (matching o (y.edge u.2 l) u.1).2
  rw [ite_eq_right l]

end Switch
end IU222FO.Decode

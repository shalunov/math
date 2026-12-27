import IU222Switching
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

def active (k : N M) (f : Fn M) (n : N M) (E : Real M)
    (F : Real M → Real M) (r : Real M) := Domain k f n E r ∧ Safe E (F (residual k r))

def turn (k : N M) (f : Fn M) (G : M.obj) (n : N M) (F : Real M → Real M) (r : Real M) :=
  let u := residual k r
  install (f (mate G n u (F u) (label k f r))) (F u)

theorem activeD (h : Chart k f) (n : N M) (E : Real M) (y : SignalD M F) :
    Region M (active k f n E F) :=
  fun r => (domainD h n E r).and (clearD acts E (y (residualD k r)))

theorem turnD (h : Chart k f) (G : M.obj) (n : N M) (y : SignalD M F) :
    SignalD M (turn k f G n F) :=
  fun r => installD ((FnV.fixed h.1).call
    (mateD G n (residualD k r) (y (residualD k r)) (labelD h r))) (y (residualD k r))

theorem turn_info (y : Symmetry x F) (o : Obstruction x n G C E) (h : Chart k f)
    (l : n ≤ pow k) (z : active k f n E F r) :
    let s := turn k f G n F r
    active k f n E F s ∧ residual k s = F (residual k r) ∧
      label k f s = mate G n (residual k r) (F (residual k r)) (label k f r) ∧
      turn k f G n F s = r := by
  let m := y.edge z.1.2 z.2
  have p := (matching o m z.1.1).1
  intro s
  have u : label k f s = _ ∧ residual k s = _ := chart_install h (tll p l) _
  refine ⟨?_,u.2,u.1,?_⟩
  · rw [active,Domain,u.2,u.1,y.invol]
    exact ⟨⟨p,z.2⟩,z.1.2⟩
  simp only [turn,u.2,u.1,y.invol,inverse_match o m z.1.1,chart_round h]

theorem turn_obs (y : Symmetry x F) (o : Obstruction x n G C E) (h : Chart k f)
    (l : n ≤ pow k) (z : active k f n E F r) (T : N M → Real M → N M) :
    observe k f (nextObs G n E T F) r = observe k f (received G T) (turn k f G n F r) := by
  obtain ⟨_,e,q,_⟩ := turn_info y o h l z
  rw [observe,nextObs,ite_eq_left z.2,observe,e,q]

end Switch
end IU222FO.Decode

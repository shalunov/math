import IU873Cover
/-! The in-model upper bound. The only inputs beyond the law are the
actual support facts from the preceding result. Matching the parameters
is not needed here: the packed random tape always reduces to the joint. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4400000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}

variable {j k : Γ → N M} {y : Γ → Real M}
open IU873.Machine (matchesAt matchesD matchesL matches_mono matches_union preimage Found foundD padded paddedD totalCount spillCount Spill spillR Passed Leak Crosses)

open IU873.Machine (Recovers PieceDomain inverse_window)
variable {B W s r C : Real M} {G : M.obj} {p q J w n m : N M}

theorem boundedProblemD (B : Real M) (G : M.obj) (p q : N M) :
    ChoiceDef M (fun k => Problem B G (BoundedBy B p k) p q) := by
  intro Δ A i x k a
  apply D.exR
  let r := RV.view (V.last A)
  exact (boundedD B (Num.const p) k.up r).and
    ((recoversD B G (Num.const p) (Num.const q) a.up r).and
    (D.TLe a.up (IU873.Machine.jumpV (joinV (RV.const _) r))).neg)

theorem no_typical_chart (ad : AD M) (g : Borel G C) :
    ¬BadChart B G (Typical B) := by
  rintro ⟨p,q,W,k,t,u⟩
  let F := fun K => Problem B G (BoundedBy B p K) p q
  have pos : Positive fun s => ∃ K, F K s := by
    refine (positive_iff _).mpr ⟨k,fun v => (large_iff W k).mp t (v.sub ?_)⟩
    intro s x
    obtain ⟨r,e,c,b⟩ := u s x
    obtain ⟨K,a⟩ := e p
    exact ⟨K,r,a,c,b⟩
  obtain ⟨K,h⟩ := positive_index ad (boundedProblemD B G p q) pos
  obtain ⟨T,j,a,b⟩ := positive_closed ad (P:=F K)
    (fun z => boundedProblemD B G p q (Num.const _) z) h
  exact no_bounded_chart g j K a b

variable {I a H K : M.obj} {b : Real M}

theorem upper_bound (ad : AD M) (d : lists M I a) (h : ImageLaw I a H b)
    (l : Listing M (essentials I a H)) (u : CoveredRows I a H)
    (f : l.Factors I a H K) : Upper l b := by
  apply byContradiction
  intro e
  obtain ⟨_,_,g,_,t⟩ := upper_failure_chart ad d h l u f e
  exact no_typical_chart ad g (t _ (typicalD b) (typical_fair ad b))

theorem supported_event (ad : AD M) (d : lists M I a) (h : ImageLaw I a H b)
    (l : Listing M (essentials I a H)) (u : CoveredRows I a H)
    (f : l.Factors I a H K) :
    M.mem (fullEvent I a H b) (coins M I a) :=
  (event_iff ad d h l).mpr ⟨u,upper_bound ad d h l u f⟩

end IU873

import IU222PortCollision
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {G : M.obj} {x C E : Real M} {f g p : Fn M}
    {T : N M → Real M → N M} {n k b d a : N M}

def PersistentTag (k : N M) (f : Fn M) (G : M.obj) (n : N M) (E : Real M)
    (T : N M → Real M → N M) (d : N M) (g p : Fn M) (b a : N M) :=
  ∃ i, i < n ∧ ∀ Q, AE M Q → ∃ r, Q r ∧ SharedScales k f G n E T d g p r ∧
    MissedBlocks k f G E n T b a (install (f i) r)

/-- A failure persists for a fixed original label, even if the
conull set is chosen after the label or depends on the tag family. -/
theorem persistent_tag (ad : AD M) (z : Obstruction x n G C E) (h : Chart k f)
    (l : n ≤ pow k) (t : Indices M T) (v : 0 < d) (e : Chart d g)
    (y : Chart (twice d) p) (bad : ¬ Eventual G n) (b : N M) (u : 0 < a) :
    PersistentTag k f G n E T d g p b a := by
  let X := residual k
  let Y := observe k f (received G T)
  let P := Domain k f n E
  let H := fun i r => Late P X Y b a r (received G T i r)
  have q : ChoiceDef M H := fun i r => lateD (domainD h n E) (residualD k)
    (observeD h (receivedD G t)) b a r (receivedD G t i r)
  have no : ¬∀ i, AE M (fun r => i < n → H i r) := by
    intro yes
    have m := codes_ae (Q:=fun i r => i < n → H i r) ad
      (fun i r => (i.lt (Num.const _)).imp (q i r)) yes
    exact bad (eventual_of_late ad h l t u ((uniform_iff ad h l q).mpr m))
  obtain ⟨i,w⟩ := not_forall.mp no
  have li : i < n := by
    apply byContradiction
    intro h₀
    exact w (ae_all (fun _ j => (h₀ j).elim))
  refine ⟨i,li,fun Q m => ?_⟩
  apply byContradiction
  intro j
  apply w
  apply ((m.both (three_systems ad z h l t v e y)).both (safe_code ad z.small).1).imp
  intro r c _
  apply byContradiction
  intro m₀
  apply j
  refine ⟨r,c.1.1,c.1.2,?_⟩
  obtain ⟨w₁,w₂⟩ := chart_install h (tll li l) r
  unfold MissedBlocks
  rw [Domain,w₁,w₂,observe,w₁,w₂]
  refine ⟨⟨li,c.2⟩,fun j => ?_⟩
  apply byContradiction
  intro no₀
  exact m₀ ⟨j,fun m u => not_not.mp (fun g => no₀ ⟨m,u,g⟩)⟩

end IU222FO.Decode

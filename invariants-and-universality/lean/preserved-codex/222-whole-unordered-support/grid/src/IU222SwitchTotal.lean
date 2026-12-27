import IU222SwitchScores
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

open Directions

theorem dist_total (ad : AD M) (y : Symmetry x F) (o : Obstruction x n G C E)
    (h : Chart k f) (l : n ≤ pow k) (t : Indices M T) (m : Lag F b d) (w : Chart d g)
    (e : i < n) (u : Safe E r) (z : Safe E (F r)) (v : Real M) (a j : N M) :
    let P := Domain k f n E
    let X := residual k
    let Y := observe k f (received G T)
    let Z := observe k f (nextObs G n E T F)
    Dist (traceAt k f G E n T b d r i v)
      (traceAt k f G E n T b d (F r) (mate G n r (F r) i) v) a j ≤
      distanceSum P X Y Z b d a g j (install (f i) r) := by
  intro P X Y Z
  let H := traceCost (traceAt k f G E n T b d r i v)
    (traceAt k f G E n T b d (F r) (mate G n r (F r) i) v) a
  let R := rowGap P X Y Z b d a g
  let U := install (f i) r
  have c := observation_change y o h t
  have A : Indices M H :=
    traceCostD (traceAtD h G E n t b d _ _ _) (traceAtD h G E n t b d _ _ _) _
  have B : Indices M R :=
    fun p q => rowGapD c.domain c.input c.left c.right b w (Num.const a) p q
  refine D.ind (r:=fun j => tally H j (tag 0) ≤ tally R j U) ?_ ?_ ?_ j
  · let i := Num.norm (V.root M)
    exact (tallyD A i (RV.const _)).le (tallyD B i (RV.const _))
  · rw [tally_zero A]; exact zle _
  intro j h₀
  rw [tally_s A,tally_s B]
  apply sum_mono h₀
  obtain ⟨s,q,p⟩ := (w.2.2 (displaced b d j r v)).mp ⟨_,rfl⟩
  apply ll (.inl (one_price ad y o h l t m e u z v a j))
  rw [← p]
  exact tally_entry (H:=fun s => scoreGap P X Y Z b d a j (g s))
    (fun i r => scoreGapD c.domain c.input c.left c.right b d (Num.const _) (Num.const _)
      ((FnV.fixed w.1).call i) r) q U

def Control (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (F : Real M → Real M) (r : Real M) :=
  Safe E r ∧ Safe E (F r) ∧ ∀ i, i < n → ∃ c, ∀ j, ∃ m, ∀ a, m ≤ a → ∀ v,
    Dist (traceAt k f G E n T b d r i v)
      (traceAt k f G E n T b d (F r) (mate G n r (F r) i) v) a j ≤ weighted c (square a)

theorem control (ad : AD M) (y : Symmetry x F) (o : Obstruction x n G C E)
    (h : Chart k f) (l : n ≤ pow k) (t : Indices M T) (m : Lag F b d) (w : Chart d g)
    (q : 0 < d) : AE M (Control k f G E n T b d F) := by
  have c := observation_change y o h t
  let R := SquareChange (Domain k f n E) (residual k) (observe k f (received G T))
    (observe k f (nextObs G n E T F)) b d g
  have B : Region M R := squareChangeD c.domain c.input c.left c.right b w
  have H : ChoiceDef M (fun i r => R (install (f i) r)) :=
    fun i r => B (installD ((FnV.fixed h.1).call i) r)
  have v := (uniform_iff ad h l (Q:=fun i r => R (install (f i) r)) H).mp (by
    apply (square_change ad c b q w).imp
    intro r z _
    rwa [chart_round h])
  apply ((safe_code ad o.small).1.both ((y.safe ad o).both v)).imp
  rintro r ⟨u,z,v⟩
  refine ⟨u,z,fun i p => ?_⟩
  obtain ⟨a,j⟩ := chart_install h (tll p l) r
  obtain ⟨C,s⟩ := v i p (by rw [Domain,a,j]; exact ⟨p,u⟩)
  refine ⟨C,fun J => ?_⟩
  obtain ⟨m₀,A⟩ := s J
  exact ⟨m₀,fun a e v => ll (dist_total ad y o h l t m w p u z v a J) (A _ e)⟩

end Switch
end IU222FO.Decode

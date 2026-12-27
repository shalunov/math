import IU222ComponentAlternative
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Likelihood
set_option maxHeartbeats 10000000
variable {G : M.obj} {T : N M → Real M → N M} {x r s E C : Real M}
    {n k m l b i j a : N M} {f : Fn M} {P Q : Real M → Prop} {X Y : Real M → Real M}

variable {d : N M}

def Low (P : Real M → Prop) (X Y : Real M → Real M) (r s : Real M) (d : N M) :=
  ∃ j, ∀ i, j ≤ i →
    Part P X Y r s (baseAt 0 d i) d 1 (twice (pow d)) ∧
    ¬Part P X Y r s (baseAt 0 d i) d (S 1) (pow d)

theorem low_of_misses (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (w : eight M < pow d) (h : Path P X Y r s) (z : ThreeBands P X Y r s d)
    (e : ¬Late P X Y 0 d r s) : Low P X Y r s d := by
  obtain ⟨j,m⟩ := neighbors p x y w h z
  obtain ⟨b,u⟩ := z.1
  refine ⟨plus j b,fun i z => (u i (ll (leQ _ _) z)).resolve_left fun a => ?_⟩
  exact e (late_of_one p x y m (ll (leP _ _) z) ((high_part _ _ _ _ _ _ _ _).mpr a))

def ResidualPath (P : Real M → Prop) (X Y : Real M → Real M) (r s : Real M) (d : N M) :=
  Path P X Y r s ∧ Overshoot P X Y r s ∧ ¬Late P X Y 0 d r s ∧
    (∀ b, ∃ i, b ≤ i ∧ Part P X Y r s (baseAt 0 d i) d 1 (pow d)) ∧
    (¬ThreeBands P X Y r s d ∨ Low P X Y r s d)

theorem residual_path (h : Chart k f) (l : n ≤ pow k) (t : Indices M T)
    (w : eight M < pow d) (v : 0 < d) (u : i < n) (z : Paths k f G E n T r)
    (g : MissedBlocks k f G E n T 0 d (install (f i) r)) :
    ResidualPath (Domain k f n E) (residual k) (observe k f (received G T)) r
      (received G T i r) d := by
  obtain ⟨a,b⟩ := chart_install h (tll u l) r
  unfold MissedBlocks at g
  simp only [observe,a,b] at g
  have q := z i u
  have p : Region M (Domain k f n E) := domainD h n E
  have X : SignalD M (residual k) := residualD k
  have Y : SignalD M (observe k f (received G T)) := observeD h (receivedD G t)
  have e : ¬ Late (Domain k f n E) (residual k) (observe k f (received G T)) 0 d r
      (received G T i r) := by
    rintro ⟨j,f⟩
    obtain ⟨m,p₀,t⟩ := g.2 j
    exact t (f m p₀)
  exact ⟨q,overshoot p X Y q,e,recurrent_advantage p X Y q v,
    or_iff_not_imp_left.mpr fun c => low_of_misses p X Y w q (not_not.mp c) e⟩

end Likelihood
end IU222FO.Decode

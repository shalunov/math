import P223Fixed
import S223Factors
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Project
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}

theorem sample_ae (ad : AD M) {e : M.obj} (u : Numbered M I e)
    {P : M.obj → Prop} (d : D (base M) P) :
    Typical M I P ↔ AE M (fun z => P (sample I e z)) := by
  have r : IU821FO.Region M (fun z => P (sample I e z)) := Dyadic.sample_region I e d
  exact (Dyadic.sample_null ad u (P:=fun r => ¬P r)
    (fun h => (r h).neg)).trans (raw_law ad r).symm

/-- Unrestricted reversal for two independently drawn countable input arrays.
The same two-site theorem applies after taking their actual tape charts. -/
theorem two_arrays (ad : AD M) (c : CountableIn M I) (q : CountableIn M J)
    (P : M.obj → M.obj → Prop)
    (d : ∀ {Γ : Type u} {A : Ctx M Γ} {r t : Γ → M.obj},
      V A r → V A t → D A (fun z => P (r z) (t z)))
    (l : D (base M) (fun r => Typical M J (P r)))
    (r : D (base M) (fun t => Typical M I (fun v => P v t)))
    (h : Typical M I (fun v => Typical M J (P v))) :
    Typical M J (fun t => Typical M I (fun v => P v t)) := by
  obtain ⟨e,f⟩ := c
  obtain ⟨g,s⟩ := q
  let R := fun z w => P (sample I e z) (sample J g w)
  have a : Event₂ M R := fun p v => d (sampleD p _ _) (sampleD v _ _)
  have k : Event₂ M (fun w z => R z w) := fun p v => a v p
  have b := (two_laws ad a (ct M) (ml M) (mr M) (neq M).symm).mpr
    (((sample_ae ad f l).mp h).imp fun z hz =>
      (sample_ae ad s (d (V.const (sample I e z)) (V.root M))).mp hz)
  apply (sample_ae ad s r).mpr
  exact ((two_laws ad k (ct M) (mr M) (ml M) (neq M)).mp b).imp fun w hw =>
    (sample_ae ad f (d (V.root M) (V.const (sample J g w)))).mpr hw

def NoAtom (M : Model.{u}) (I a Y : M.obj) :=
  ∀ d, Typical M I (fun r => Output M I a Y r ≠ d)

theorem no_atom (ad : AD M) (c : CountableIn M I)
    (h : Minimal M I a Y F) (hi : M.mem i F) : NoAtom M I a Y := by
  intro d
  apply byContradiction
  intro b
  have t := (zero_one_of_ad M ad c (fun r => Output M I a Y r = d)
    (by unfold Output; cp223) (fun r v _ _ e => by unfold Output; rw [flip_draw e])).resolve_right
    (pos_iff.mpr b)
  have p := (factor_essential ad c h.1 h.2 i).mp hi
  obtain ⟨_,_,v,u,w⟩ := Path.pos_exists (Path.pos_inter p
    (typical_pair (old_typical t) (new_typical t i)))
  exact v (u.trans w.symm)

/-- A diffuse output almost surely escapes every fixed lower cone, even
a cone with nonstandard program indices. -/
theorem outside_lower (ad : AD M) (c : CountableIn M I)
    (u : NoAtom M I a Y) (hd : ∃ w : Real M, degree w = d) :
    Typical M I (fun r => ¬Lower M (Output M I a Y r) d) := by
  have l := cone_all ad c hd (fun z r => Output M I a Y r ≠ degree z)
    (by intro g; unfold Output; cp223) (fun z _ => u _)
  apply l.imp
  rintro _ _ v ⟨x,e,q⟩
  exact v x q e.symm

/-- The second law may come from another family, parameter graph and index set. -/
theorem escapes_constants (ad : AD M) (c : CountableIn M I) (q : CountableIn M J)
    (u : NoAtom M I a Y) (w : OneOutput M J W) (b : M.obj) :
    Typical M I (fun r => ¬C M J b W (Output M I a Y r)) := by
  have p := two_arrays ad q c (fun t r => ¬Lower M (Output M I a Y r) (Output M J b W t))
    (by intro Γ A r t h k; apply D.neg; apply d_lower <;> unfold Output <;> cp223)
    (by unfold Lower Output; cp223) (by unfold Lower Output; cp223)
    (typical_all fun t _ => outside_lower ad c u (w _ (draw_degrees _ _ _ _)))
  exact p.imp fun _ _ x v => pos_iff.mp v x

end IU223FO.Project

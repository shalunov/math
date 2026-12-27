import IU222FreeResidual
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600

open Directions Likelihood

variable {G : M.obj} {x C E : Real M} {f g p : Fn M} {T U V₀ : N M → Real M → N M}
    {n k d : N M}

def OnTape (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n d : N M)
    (T U V₀ : N M → Real M → N M) (g p : Fn M) (r : Real M) :=
  let J := slots T U V₀
  RegularSlots G E n d T U V₀ r ∧ SharedScales k f G n E J d g p r ∧
    JointExpense k f G n E J d r ∧ Paths k f G E n J r

structure ProfileResidue (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n d : N M)
    (T U V₀ : N M → Real M → N M) (g p : Fn M) : Prop where
  labels : Triple G E n d T U V₀
  coded : Indices M (slots T U V₀)
  cases : Outcome k f G E n d T U V₀ g p
  together : AE M (OnTape k f G E n d T U V₀ g p)
  fails : ∀ b u, 0 < u → ∃ i, i < n ∧ ∀ Q, AE M Q → ∃ r, Q r ∧
    OnTape k f G E n d T U V₀ g p r ∧
    MissedBlocks k f G E n (slots T U V₀) b u (install (f i) r)
  persistent : ∃ i, i < n ∧ ∀ Q, AE M Q → ∃ r, Q r ∧
    OnTape k f G E n d T U V₀ g p r ∧
    ResidualPath (Domain k f n E) (residual k) (observe k f (received G (slots T U V₀)))
      r (received G (slots T U V₀) i r) d

theorem profile_residue (ad : AD M) (o : Obstruction x n G C E)
    (h : Chart k f) (l : n ≤ pow k) (a : Chart d g) (y : Chart (twice d) p)
    (w : eight M < pow d) (t : Triple G E n d T U V₀) :
    ProfileResidue k f G E n d T U V₀ g p := by
  have u : AE M (OnTape k f G E n d T U V₀ g p) := by
    apply ((t.budget ad o h l a y).both (paths ad o h l t.indices)).imp
    exact fun _ q => ⟨q.1.1,q.1.2.1,q.1.2.2,q.2⟩
  have j (b m : N M) (v : 0 < m) :
      ∃ i, i < n ∧ ∀ Q, AE M Q → ∃ r, Q r ∧ OnTape k f G E n d T U V₀ g p r ∧
        MissedBlocks k f G E n (slots T U V₀) b m (install (f i) r) := by
    obtain ⟨i,e,z⟩ := t.misses ad o h l a y b m v
    refine ⟨i,e,fun Q q => ?_⟩
    obtain ⟨r,⟨c,w⟩,_,_,_,g⟩ := z _ (q.both u)
    exact ⟨r,c,w,g⟩
  refine ⟨t,t.indices,t.outcome ad o h l a y,u,j,?_⟩
  obtain ⟨i,e,z⟩ := j 0 d t.positive
  refine ⟨i,e,fun Q q => ?_⟩
  obtain ⟨r,c,z₀,m⟩ := z _ q
  exact ⟨r,c,z₀,residual_path h l t.indices w t.positive e z₀.2.2.2 m⟩

end IU222FO.Decode

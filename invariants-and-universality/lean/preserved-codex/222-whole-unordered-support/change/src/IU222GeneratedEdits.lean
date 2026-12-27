import IU222ColumnPulse
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Directions
open IU863.Labels.Walsh (toggleBit toggled toggleD)
set_option maxHeartbeats 8000000
variable {d n i j p q k b : N M} {s t r u v w x C E : Real M} {G : M.obj}
    {R : Real M → Real M → Prop} {F : Real M → N M → N M → Prop}


structure Generated (b d : N M) (R : Real M → Real M → Prop) : Prop where
  coded : BinaryD M R
  swap : ∀ {s t}, R s t → R t s
  chain : ∀ {s t u}, R s t → R t u → R s u
  first : ∀ r w, Level b w → R r (change b w r)
  translate : ∀ r p, p < d → R r (shear b d p p 0 r)

theorem first_block (h : Generated b d R) (v : High b r s) : R r s := by
  obtain ⟨w,z,y,_⟩ := prefix_transitive b r s
  have e : change b w r = s := by
    apply Real.by_bit
    intro i
    rcases split_lt i b with t|t
    · exact y _ t
    exact (zero_bit (by rw [clip_bit,ite_eq_right (nlt t)])).trans (v _ t)
  exact e ▸ h.first r w z

theorem across (h : Generated b d R) (l : 0 < d)
    (g : ∀ r s, High k r s → R r s) (v : High (S k) r s)
    (a : bit r k = 0) (u : bit s k = 1) : R r s := by
  rcases split_lt k b with e|e
  · exact first_block h (fun _ t => v _ (ll (Sle.mpr e) t))
  obtain ⟨p,t,y⟩ := block_digit l e
  apply h.chain (h.swap (g _ _ (pad_high _ r)))
  apply h.chain (h.translate _ p t)
  apply g
  generalize block b d k = j at y
  subst k
  exact pulse_high t a u v

/-- Unit column additions and the finite initial chart suffice for
edits at arbitrary internal depth. -/
theorem generate (h : Generated b d R) (l : 0 < d) (z : TailEq r s) : R r s := by
  obtain ⟨m,v⟩ := z
  refine D.ind (r:=fun k => ∀ u w, High k u w → R u w) ?_ ?_ ?_ m r s v
  · let i := Num.norm (V.last (base M).up.up)
    let k := (Num.norm (V.root M)).up.up.up
    let u := (RV.view (V.last (base M))).up
    let w := RV.view (V.last (base M).up)
    exact D.allR (D.allR ((D.allN ((k.le i).imp ((bitD u.up i).eq (bitD w.up i)))).imp
      (h.coded u w)))
  · exact fun _ _ w => first_block h (fun i _ => w i (zle _))
  intro k g u w a
  by_cases t : bit u k = bit w k
  · refine g u w (fun i e => ?_)
    rcases e with rfl|e
    · exact t
    exact a i (Sle.mpr e)
  rcases bit_cases u k with i|i <;> rcases bit_cases w k with j|j
  · exact (t (i.trans j.symm)).elim
  · exact across h l g a i j
  · exact h.swap (across h l g (fun i e => (a i e).symm) j i)
  exact (t (i.trans j.symm)).elim

end Directions
end IU222FO.Decode

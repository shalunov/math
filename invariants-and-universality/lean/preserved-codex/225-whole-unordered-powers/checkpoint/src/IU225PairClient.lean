import IU225PrincipalClient
import IU225NativePairLowers
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Necessity
open IU225.Avoid IU225.Shuffle IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
variable {A B : ListCode M} {a b c d E F H Z : M.obj} {q x y z i j : N M}

open IU225.AEToFull

/-- Arbitrary fixed base rows on the first two stripes of the original tape.
The relative cone conclusion comes from the published computation theorem. -/
theorem nativeTwoReals (ad : AD M) : TwoReals M := by
  intro u v
  obtain ⟨s,hs⟩ := code (M:=M) (f:=fun _ => 1) (by fd)
  obtain ⟨b,hb⟩ := seq_exists M (f:=fun i => if i = 0 then u.v else v.v) (by apply V.ite <;> fd)
  let T : ListCode M := ⟨M.omega,s,b,fun p _ => by rw [hs]; exact IU823FO.next 0⟩
  have row0 : T.baseAt 0 = u := by
    change view M (read M b (0 : N M).v) = u
    rw [hb,ite_eq_left rfl,view_eq]
  have row1 : T.baseAt 1 = v := by
    change view M (read M b (1 : N M).v) = v
    rw [hb,ite_eq_right nz,view_eq]
  have e : cp (0 : N M) 0 = 0 := by simp [cp]
  have f : cp (1 : N M) 0 = 1 := by simp [cp,show (1 : N M) = S 0 from rfl,ts]
  have h := native_pair_lowers T ad (T.start (p:=0) (N.ok _)) (T.start (p:=1) (N.ok _))
    (fun k => nz (cp_inj k).1.symm)
  simp only [lo_cp,row0,row1] at h
  simp only [e,f] at h
  exact h.mono fun _ p t a b => (p.2 t a b).1

end IU225.Necessity

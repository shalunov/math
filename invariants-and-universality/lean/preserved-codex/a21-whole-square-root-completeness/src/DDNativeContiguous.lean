import DDNativeCopyEmbed
import DGNames

namespace ToralAbC.Nested.Descent.Shift.Paired.Native

structure ContiguousCopy {A : Type} (W V : List A) where
  beginAt : Nat
  bound : beginAt+W.length ≤ V.length
  readAt : ∀ i < W.length, V[beginAt+i]? = W[i]?

def ContiguousCopy.trans {A : Type} {U W V : List A} (p : ContiguousCopy U W)
    (q : ContiguousCopy W V) : ContiguousCopy U V where
  beginAt := q.beginAt+p.beginAt
  bound := by have hp := p.bound; have hq := q.bound; omega
  readAt i hi := by
    rw [Nat.add_assoc, q.readAt (p.beginAt+i) (by have hp := p.bound; omega), p.readAt i hi]

end ToralAbC.Nested.Descent.Shift.Paired.Native

namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel Decoration
open Descent.Shift.Paired.Native
open Equiv

variable (T : Trees) (e : Tolerances) {n : Nat}

noncomputable def actual_word_copy (j : Row T (n+1)) (m : Fin (angleAt T e n).q)
    (d : Fin (Twist.blocks n (angleAt T e n).q)) (z : Fin (actual T e n).c.val)
    (v : Fin (copies T e n-1)) :
    ContiguousCopy (twisted T e n (fromSite T e n j (finProdFinEquiv (d,z))))
      (twisted T e (n+1) j) := by
  let a := angleAt T e n
  let c := (actual T e n).c.val
  let l := copies T e n
  let q := a.q
  let rho : Fin q → Fin (Twist.blocks n q) → Nat := fun m d => residue n a m.val d.val
  let b := cellBase q l m d z + (q-rho m d+v.val*q)
  let W := twisted T e n (fromSite T e n j (finProdFinEquiv (d,z)))
  have hW : W.length = q := size_twisted T e n _
  refine ⟨b, ?_, ?_⟩
  · let t : Fin q := ⟨q-1,by have hq := a.pos; change 0 < q at hq; omega⟩
    have hs (m d) : rho m d ≤ q := Nat.le_of_lt (Nat.mod_lt _ a.pos)
    have hb := (copyAt (C:=c) (l:=l) rho hs (m,d,z,v,t)).isLt
    change cellBase q l m d z + (q-rho m d+v.val*q+t.val) < q*Twist.blocks n q*c*l*q at hb
    have hV : (twisted T e (n+1) j).length = q*Twist.blocks n q*c*l*q := by
      rw [expansion]
      exact (twist_length (at_least_two T e n)
        (fun u => size_twisted T e n (fromSite T e n j u))).trans (by dsimp [q,c,l]; ac_rfl)
    rw [hW,hV]
    have hq := a.pos
    change 0 < q at hq
    dsimp [b,t] at *
    omega
  · intro i hi
    rw [expansion]
    have h := twist_contains_each_old_copy a (blocksAt T e n j).w
      (fun u => size_twisted T e n (fromSite T e n j u)) m d z v ⟨i,by rwa [hW] at hi⟩
    change (twist n a c l (blocksAt T e n j).w)[cellBase q l m d z + (q-rho m d+v.val*q+i)]? = W[i]? at h
    simpa only [b,Nat.add_assoc] using h

#print axioms actual_word_copy
end ToralAbC.Nested.DualGauge

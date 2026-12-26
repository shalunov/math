import Threshold843
import Limsup843

open IU823FO IU16410 Classical
noncomputable section
namespace IU843FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200
open IU842 (G NN Mass mass fn law sub allY)

theorem digit_envelope {X m : M.obj} (lm : law M.empty M.omega (allY X) m)
    (T : M.obj) :
    Inside (thresholds M X m T) ∧
    ∃ a, sub a X ∧ G m a M.empty ∧
      ∀ t, M.mem t X → ¬ M.mem t a → Bdd (digit M T t) (thresholds M X m T) := by
  have ih := thresholds_internal X m T
  refine ⟨ih,?_⟩
  obtain ⟨f,ff,df⟩ := event_series X
    (fun i t => thresholds M X m T i < digit M T t i)
    (fun di dt => ((FnV.fixed ih).call di).lt (digitD T di dt))
  have fee : ∀ (i : NN (sameZF M)) b, G f i.val b →
      i.next.fee + mass (sameZF M) m b ≤ i.fee := by
    intro i b ib
    let n : N M := ⟨i.val,i.nat⟩
    obtain ⟨c,hc,p⟩ := (least_threshold lm T n).1
    have eq : c = b := M.ext _ _ fun t => (hc t).trans (df n b ib t).symm
    subst c
    exact (pay_iff lm (ff.typed ib).2 n).mp p
  obtain ⟨a,li,ax,ga⟩ := null_limsup (sameZF M) lm ff fee
  refine ⟨a,ax,ga,?_⟩
  intro t ht ha
  by_contra no
  apply ha
  apply (li t).mpr
  intro i hi
  let k : N M := ⟨i,hi⟩
  have ex : ∃ n : N M, k ≤ n ∧ thresholds M X m T n < digit M T t n := by
    by_contra bad
    exact no ⟨k,fun n hn => (total _ _).resolve_right (fun u => bad ⟨n,hn,u⟩)⟩
  obtain ⟨n,kn,h⟩ := ex
  obtain ⟨b,nb⟩ := ff.val n.ok
  have sk : sub k.v n.v := by
    rcases kn with e|lt
    · rw [e]; exact .refl _
    · exact (sameZF M).transNat n.ok _ lt
  exact ⟨_,b,n.ok,sk,nb,(df n b nb t).mpr ⟨ht,h⟩⟩

theorem Bdd.trans {f g h : Fn M} (u : Bdd f g) (v : Bdd g h) : Bdd f h := by
  obtain ⟨i,p⟩ := u
  obtain ⟨j,q⟩ := v
  exact ⟨plus i j,fun k hk => ll (p k (ll (leP i j) hk)) (q k (ll (leQ i j) hk))⟩

end IU843FO

import IU892LevelComplements
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w c mu f g F G a b d v x y z i j k m n t s u' H U V R T : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

open IU.SmallTests.Grouped IU.SmallTests.Paste
open IU821FO (pow pow_pos)
variable {J A W P K h : X} (ad : AD w)
variable {Q X' L Y D' : X}

open IU823FO (leP leQ ll ltS Sle nlt split_lt total refl next trans tll llt)
variable {o r p q l E D₀ ν κ : X}

include hm in
theorem two_caps (ha : BorelSet a c w) (u : DiffSet b c a)
    (m r n i j : N B) (n0 : 0 < n) (j0 : 0 < j) (sum : plus m r = n)
    (up : ¬ PositiveAt mu a m.v n.v) (lo : ¬ PositiveAt mu b r.v n.v) :
    PositiveAt mu a i.v j.v ↔ times i n < times m j := by
  constructor
  · exact fun p => (split_lt _ _).resolve_right fun l => up (pos_le Z hw hm n0 l p)
  intro l
  by_contra bad
  have h := mt (pos_scale Z hw hm (a:=a) i j n j0 n0).mp bad
  have k := mt (pos_scale Z hw hm (a:=b) r n j n0 j0).mp lo
  rw [times_comm n j] at k
  have v : JoinSet c a b := by
    intro x
    rw [u x]
    exact ⟨fun t => (Classical.em (x ∈ₘ a)).imp_right fun z => ⟨t,z⟩,
      fun q => q.elim (ha.1 _) And.left⟩
  have z := sum_bound Z hw hm ha (ha.diff u) (fun x xa xb => ((u _).mp xb).2 xa)
    v _ _ _ h k
  obtain ⟨_,_,_,_,_,full,_⟩ := hm
  apply z
  refine full _ _ (rat Z hw _ _ (time_pos j0 n0)) ?_
  change plus (times i n) (times r j) < times j n
  have lt := IU823FO.strictR (times r j) l
  rw [IU823FO.comm (times r j) (times i n),IU823FO.comm (times r j),← times_plus,
    sum,times_comm n j] at lt
  exact lt

include hc hm in
theorem exact_push (ck : Closed k c w) (atom : NoPointMass mu k c w) (fine : Fine mu k w)
    (H : Distribution Z hw mu c k d f) (push : Push mu ν f c w) :
    Fair Z hw ν c := by
  refine ⟨push.1,?_⟩
  intro n m P h sub a reg i j
  obtain ⟨r,comp,eq⟩ := relative_card h sub
  obtain ⟨b,db⟩ := Z.diff c a
  have rb : Region c (fun x =>
      IU821FO.Level n (IU821FO.Cyl (bits Z hw x) n) ∧ ¬ P (IU821FO.Cyl (bits Z hw x) n)) b := by
    intro x
    rw [db x,reg x]
    exact ⟨fun e => ⟨e.1,⟨_,rfl⟩,fun p => e.2 ⟨e.1,p⟩⟩,fun e => ⟨e.1,fun q => e.2.2 q.2⟩⟩
  rw [← times_pow,← times_pow]
  exact two_caps Z hw push.1 (level_borel Z hw hc reg) db m r _ _ _ (pow_pos _) (pow_pos _) eq
    (level_cap Z hw hc hm ck atom fine H push n m P h reg)
    (level_cap Z hw hc hm ck atom fine H push n r _ comp rb)

#print axioms exact_push
end IU892Transfer

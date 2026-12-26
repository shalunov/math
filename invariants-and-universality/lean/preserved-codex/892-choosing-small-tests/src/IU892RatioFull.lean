import IU892RatioUnit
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
theorem mass_above_zero (bk : BorelSet k c w) (nk : ¬ NullBorel mu k c w) :
    ∃ j : N B, 0 < j ∧ PositiveAt mu k (1 : N B).v j.v := by
  by_contra no
  exact nk (dyadic_null Z hw hm bk fun j p => no ⟨_,pow_pos j,p⟩)

include hm in
theorem ratio_full (bk : BorelSet k c w) (nk : ¬ NullBorel mu k c w)
    (i j : N B) (ij : i < j) : RatioAt mu k k i.v j.v w := by
  obtain ⟨n,n0,h⟩ := mass_above_zero Z hw hm bk nk
  have j0 := llt (IU823FO.zle _) ij
  let l := times n j
  have l0 : 0 < l := time_pos n0 j0
  have b := (pos_scale Z hw hm 1 n j n0 j0).mpr h
  rw [times_one] at b
  obtain ⟨p,v⟩ := ceiling_exists Z hw hm l.ok k
  let t : N B := ⟨p,v.1⟩
  have vt : Ceiling mu k l.v t.v w := v
  have jt : j < t := (split_lt _ _).resolve_right fun e =>
    v.2.1 (pos_down Z hw hm l0 e b)
  obtain ⟨s,es⟩ : ∃ s, t = S s := (IU823FO.casesN t).resolve_left fun h =>
    IU823FO.lt0 _ (h ▸ jt)
  rw [es] at jt
  have vv : Ceiling mu k l.v (S s).v w := es ▸ vt
  have m : times i (S s) ≤ times s j := by
    rw [times_flip,times_comm s j]
    have js := ltS.mp jt
    have q := times_le s (Sle.mpr ij)
    rw [time_succ] at q
    exact ll (IU823FO.monoR _ (ll (.inr ij) js)) q
  refine (ratio_read Z hw hm i j).mpr ⟨j0,S s,l,⟨tll j0 (.inr jt),l0,vv.2.1⟩,
    pos_le Z hw hm (k:=s) (l:=l) (time_pos j0 l0) ?_ (vv.2.2 s.v (next s))⟩
  rw [← times_assoc s j l]
  exact times_le _ m

include hm in
theorem above_one (k : X) : AboveMass Z hw mu k 1 1 := by
  refine ⟨next _,next _,?_⟩
  rintro ⟨r,g,t⟩
  obtain ⟨_,_,_,u,_⟩ := hm
  exact Z.irrefl _ ((u _ _ g).record t).2

include hm in
theorem ratio_change (i j p q u v : N B) (j0 : 0 < j) (v0 : 0 < v)
    (le : times u q ≤ times p v)
    (h : PositiveAt mu a (times i p).v (times j q).v) :
    PositiveAt mu a (times i u).v (times j v).v := by
  refine pos_le Z hw hm (time_pos j0 v0) ?_ h
  rw [mul_exchange i u j q,mul_exchange i p j v,times_comm (times i j),times_comm (times i j)]
  exact times_le _ le

#print axioms ratio_full
end IU892Transfer

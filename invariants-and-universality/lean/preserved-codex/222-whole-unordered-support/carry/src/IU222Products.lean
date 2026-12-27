import IU222LiftedLaw
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {a b c d : N M}

theorem wt_zero (i : N M) : weighted 0 i = 0 := by
  apply D.ind (r:=fun i => weighted 0 i = 0) _ (weighted_zero _) _ i
  · exact (weightedD (Num.const _) (Num.norm (V.root _))).eq (Num.const _)
  intro i h; rw [weighted_s,h,p0]

theorem wt_s (i j : N M) : weighted (S i) j = plus (weighted i j) j := by
  apply D.ind (r:=fun j => weighted (S i) j = plus (weighted i j) j) _ _ _ j
  · let x := Num.norm (V.root M)
    exact (weightedD (Num.const _) x).eq ((weightedD (Num.const _) x).add x)
  · rw [weighted_zero,weighted_zero,p0]
  intro j h
  rw [weighted_s,h,weighted_s,ps,ps,add_assoc,add_assoc,comm j i]

theorem wt_comm (i j : N M) : weighted i j = weighted j i := by
  apply D.ind (r:=fun j => weighted i j = weighted j i) _ _ _ j
  · let x := Num.norm (V.root M)
    exact (weightedD (Num.const _) x).eq (weightedD x (Num.const _))
  · rw [weighted_zero,wt_zero]
  intro j h; rw [weighted_s,h,wt_s]

theorem wt_add (i j k : N M) :
    weighted i (plus j k) = plus (weighted i j) (weighted i k) := by
  apply D.ind (r:=fun k => weighted i (plus j k) = plus (weighted i j) (weighted i k)) _ _ _ k
  · let x := Num.norm (V.root M)
    exact (weightedD (Num.const _) ((Num.const _).add x)).eq
      ((Num.const _).add (weightedD (Num.const _) x))
  · rw [p0,weighted_zero,p0]
  intro k h
  rw [ps,weighted_s,h,weighted_s,add_assoc]

theorem wt_assoc (i j k : N M) :
    weighted (weighted i j) k = weighted i (weighted j k) := by
  apply D.ind (r:=fun k => weighted (weighted i j) k = weighted i (weighted j k)) _ _ _ k
  · let x := Num.norm (V.root M)
    exact (weightedD (Num.const _) x).eq (weightedD (Num.const _) (weightedD (Num.const _) x))
  · rw [weighted_zero,weighted_zero,weighted_zero]
  intro k h; rw [weighted_s,h,weighted_s,wt_add]

theorem wt_swap (i j k : N M) :
    weighted (weighted i j) k = weighted (weighted i k) j := by
  rw [wt_assoc,wt_comm j,← wt_assoc]

theorem wt_monoR (i : N M) (h : b ≤ c) : weighted i b ≤ weighted i c := by
  obtain ⟨k,rfl⟩ := IU821FO.apart h
  rw [wt_add]; exact leP _ _

theorem wt_monoL (i : N M) (h : b ≤ c) : weighted b i ≤ weighted c i := by
  rw [wt_comm b,wt_comm c]; exact wt_monoR _ h

theorem wt_positive (h : 0 < b) (u : 0 < c) : 0 < weighted b c := by
  have v := wt_monoR b (Sle.mpr u)
  rw [weighted_s,weighted_zero,zp] at v
  exact tll h v

theorem wt_strict (h : 0 < a) (u : b < c) : weighted a b < weighted a c := by
  have v := wt_monoR a (Sle.mpr u)
  rw [weighted_s] at v
  have e := strictR (weighted a b) h
  rw [p0] at e
  exact tll e v

theorem wt_stretch (a b k : N M) :
    weighted a (stretch b k) = stretch (weighted a b) k := by
  apply D.ind (r:=fun k => weighted a (stretch b k) = stretch (weighted a b) k) _ _ _ k
  · let x := Num.norm (V.root M)
    exact (weightedD (Num.const _) (stretchD (Num.const _) x)).eq
      (stretchD (Num.const _) x)
  · rw [stretch_zero,stretch_zero]
  intro i h; rw [stretch_s,wt_add,h,stretch_s]

theorem wt_scale (a b k : N M) :
    weighted (stretch a k) b = stretch (weighted a b) k := by
  rw [wt_comm,wt_stretch,wt_comm b]

theorem wt_one (a : N M) : weighted a 1 = a := by
  rw [show (1 : N M) = S 0 from rfl,weighted_s,weighted_zero,zp]

theorem wt_pow (a k : N M) : weighted a (pow k) = stretch a k := by
  rw [pow,wt_stretch,wt_one]

end IU222FO.Decode

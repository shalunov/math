module

public import Minkowski50.Hermite

@[expose] public section

namespace Inhomogeneous.Cert
open Real

def coast {K : Type} [Field K] (r t : K) : K :=
  1 - ((r^2+t^2-1/2)/(2*r*t))^2

noncomputable def hundred (r : ℕ) : ℝ := (r:ℝ)/100

def value {K : Type} [Field K] (d s : ℕ) (r t w : K) : K :=
  w^2*16*r^(2*s+2)*t^2*(coast r t)^(d+1)

def price {K : Type} [Field K] (d : ℕ) (r t p : K) : K :=
  ((d:K)+1)^2*2*p*d*(1-(((d-1:ℕ):K)/((d:K)+3))*coast r t)^2

def Edge (d s : ℕ) (r t w : ℝ) : Prop :=
  0 < coast r t ∧ price d r t π ≤ value d s r t w

def edgeOK (d s r t w : ℕ) : Bool :=
  let a := (r:ℚ)/100
  let b := (t:ℚ)/100
  decide (0 < coast a b ∧ price d a b piHi ≤ value d s a b w)

lemma edge_sound {d s r t w : ℕ} (h : edgeOK d s r t w = true) :
    Edge d s (hundred r) (hundred t) w := by
  simp only [edgeOK, decide_eq_true_eq] at h
  have hc := (Rat.cast_lt (K:=ℝ)).mpr h.1
  have hp := (Rat.cast_le (K:=ℝ)).mpr h.2
  simp only [price,value,coast,Rat.cast_pow,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,
    Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] at hc hp
  constructor
  · exact hc
  · apply le_trans _ hp
    have hπ := piHi_gt.le
    unfold price hundred coast
    gcongr

structure Arc where
  top : ℕ
  center : ℕ
  weight : ℕ

def Arc.ok (d s a : ℕ) (r : Arc) : Bool :=
  decide (a < r.top ∧ 10000 ≤ 2*r.center^2) &&
    edgeOK d s a r.center r.weight && edgeOK d s r.top r.center r.weight

def tailCost {K : Type} [Field K] (d s : ℕ) (p : K) : K :=
  2*p*((d:K)+1)*2^d*((d:K)+1)^2*(s:K)^2

def tailValue {K : Type} [Field K] (d s : ℕ) (r w : K) : K :=
  w^2*((s-d:ℕ):K)^2*r^(2*(s-d))

def tailOK (d s r w : ℕ) : Bool :=
  decide (tailCost d s piHi ≤ tailValue d s ((r:ℚ)/100) w)

lemma tail_sound {d s r w : ℕ} (h : tailOK d s r w = true) :
    tailCost d s π ≤ tailValue d s (hundred r) w := by
  unfold tailOK at h
  have hp := (Rat.cast_le (K:=ℝ)).mpr (of_decide_eq_true h)
  simp only [tailCost,tailValue,Rat.cast_pow,Rat.cast_add,Rat.cast_mul,
    Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one] at hp
  apply le_trans _ hp
  have hπ := piHi_gt.le
  unfold tailCost
  gcongr

def sweep (d s start last : ℕ) : List Arc → Bool
 | [] => tailOK d s start last
 | r::rs => r.ok d s start && sweep d s r.top last rs

def cost (last : ℕ) : List Arc → ℕ
 | [] => last
 | r::rs => r.weight + cost last rs

end Inhomogeneous.Cert

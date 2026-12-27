import IU873Cycle
/-! Least upper bounds for internally finite, definable families of reals.
The induction runs in the supplied model even for nonstandard finite m. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}


def FamilyR (M : Model.{u}) (v : N M → Real M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M}, Num A i → RV A (fun t => v (i t))

def woven (m : N M) (v : N M → Real M) :=
  tape fun t => bit (v (lo (splitAtN m t))) (hi (splitAtN m t))

variable {v : N M → Real M} {m : N M}

theorem woven_bit (d : FamilyR M v) (m t : N M) :
    bit (woven m v) t = bit (v (lo (splitAtN m t))) (hi (splitAtN m t)) := by
  let u := splitD m (Num.norm (V.root M))
  have h : Inside (fun t => bit (v (lo (splitAtN m t))) (hi (splitAtN m t))) :=
    graph_exists (bitV (d u.lo) u.hi)
  rw [woven,h.bit_tape,bit_bool]

theorem woven_read (d : FamilyR M v) {r : N M} (h : r < m) (i : N M) :
    bit (woven m v) (pos m r i) = bit (v r) i := by
  rw [woven_bit d,split_pos h,lo_cp,hi_cp]

theorem woven_left (d : FamilyR M v) {r : N M} (h : r < m) :
    TLe (v r) (woven m v) :=
  ((Computes.self (bitIn (woven m v))).ap (comp_pos _ m r)).cong (woven_read d h)

def masked (m k : N M) (a : Real M) :=
  tape fun t => if lo (splitAtN m t) < k then bit a t else 0

theorem maskedV (m : N M) (u : Num A i) (v : RV A x) :
    RV A (fun t => masked m (i t) (x t)) := by
  let t := Num.norm (V.last A)
  exact FnV.tape (t:=fun z t => if lo (splitAtN m t) < i z then bit (x z) t else 0)
    (Num.cond ((splitD m t).lo.lt u.up) (bitV v.up t) (Num.const _))

theorem masked_bit (m k : N M) (a : Real M) (t : N M) :
    bit (masked m k a) t = if lo (splitAtN m t) < k then bit a t else 0 := by
  let u := Num.norm (V.root M)
  have r : Inside (fun t => if lo (splitAtN m t) < k then bit a t else 0) :=
    graph_exists (Num.cond ((splitD m u).lo.lt (Num.const k)) (bitV (RV.const a) u) (Num.const _))
  rw [masked,r.bit_tape]
  split
  · exact bit_bool _ _
  exact b0

theorem woven_le (d : FamilyR M v) (p : 0 < m) {y : Real M}
    (h : ∀ r, r < m → TLe (v r) y) : TLe (woven m v) y := by
  let a := woven m v
  have full : masked m m a = a := by
    apply Real.by_bit
    intro t
    rw [masked_bit,ite_eq_left (split_inv p t).1]
  change TLe a y
  rw [← full]
  apply D.ind (r:=fun k => k ≤ m → TLe (masked m k a) y) _ _ _ m (refl _)
  · let k := Num.norm (V.root M)
    exact (k.le (Num.const _)).imp (D.TLe (maskedV m k (RV.const a)) (RV.const y))
  · intro _
    apply (Computes.kon 0).cong
    intro t
    rw [masked_bit,ite_eq_right (lt0 _)]
  intro k ih l
  have prior : Computes (bit y) (bit (masked m k a)) := ih (ll (.inr (next _)) l)
  have curr : Computes (bit y) (bit (v k)) := h _ (Sle.mp l)
  let r := comp_split (bit y) m
  apply (r.left.iflt (Computes.kon k) prior
    (r.left.iflt (Computes.kon (S k)) (curr.ap r.right) (Computes.kon 0))).cong
  intro t
  rw [masked_bit,masked_bit]
  split
  next b => rw [ite_eq_left (trans b (next k))]
  next b =>
    split
    next e =>
      have u := (ltS.mp e).resolve_right b
      change _ = bit (woven m v) t
      rw [woven_bit d,u]
    rfl

theorem woven_lub (d : FamilyR M v) (p : 0 < m) (y : Real M) :
    TLe (woven m v) y ↔ ∀ r, r < m → TLe (v r) y :=
  ⟨fun h _ t => (woven_left d t).trans h,woven_le d p⟩

end IU873

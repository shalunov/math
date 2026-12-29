import RR.ModelChartReader

/-! Turn an arbitrary internal table of dyadic brackets into the strict
coordinate code. Table entries are endpoints, not chosen binary expansions.
Every scale and coordinate index ranges over the model's own numbers. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Chart
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
variable {B r s : Real M} {k n m t l : N M} {f : Fn M}

structure Brackets (f : Fn M) : Prop where
  inside : Inside f
  narrow : ∀ i n, hi (f (cp i n)) ≤ S (lo (f (cp i n)))
  coherent : ∀ i n m, stretch (lo (f (cp i n))) m ≤ stretch (hi (f (cp i m))) n

def exponent (i : N M) := lo (hi (hi (hi i)))
def sign (i : N M) := hi (hi (hi (hi i)))

def credit (f : Fn M) (i n : N M) :=
  plus (if sign i = 0 then stretch (lo (f (cp (lo i) n))) (exponent i) else 0)
    (stretch (lo (hi i)) n)

def debt (f : Fn M) (i n : N M) :=
  plus (if sign i = 0 then 0 else stretch (hi (f (cp (lo i) n))) (exponent i))
    (stretch (lo (hi (hi i))) n)

def top (f : Fn M) (i n : N M) :=
  plus (if sign i = 0 then stretch (hi (f (cp (lo i) n))) (exponent i) else 0)
    (stretch (lo (hi i)) n)

def baseCost (f : Fn M) (i n : N M) :=
  plus (if sign i = 0 then 0 else stretch (lo (f (cp (lo i) n))) (exponent i))
    (stretch (lo (hi (hi i))) n)

def record (f : Fn M) :=
  tape (fun i => if ∃ n, debt f i n < credit f i n then 1 else 0)

theorem costD (g : Inside f) (a : Num A i) (b : Num A j) :
    D A (fun z => debt f (i z) (j z) < credit f (i z) (j z)) := by
  have e := a.hi.hi.hi.hi.eq (Num.const 0)
  have w := (FnV.fixed g).call (a.lo.cp b)
  exact ((Num.cond e (Num.const _) (stretchD w.hi a.hi.hi.hi.lo)).add
    (stretchD a.hi.hi.lo b)).lt
      ((Num.cond e (stretchD w.lo a.hi.hi.hi.lo) (Num.const _)).add (stretchD a.hi.lo b))

theorem recorded (g : Inside f) (i : N M) :
    bit (record f) i = 1 ↔ ∃ n, debt f i n < credit f i n := by
  have v : Inside (fun i => if ∃ n, debt f i n < credit f i n then (1 : N M) else 0) :=
    graph_exists (Num.cond (D.exN (costD g (Num.norm (V.root M)).up
      (Num.norm (V.last _)))) (Num.const _) (Num.const _))
  rw [record,v.bit_tape]
  split
  · exact iff_of_true b1 (by assumption)
  exact iff_of_false (by rw [b0]; exact Ne.symm nz) (by assumption)

theorem test_at (g : Inside f) (i t u p : N M) :
    BoundAt (record f) i t u p ↔
      if t = 0 then ∃ n, stretch (top f i n) p < plus (stretch (baseCost f i n) p) (stretch u n)
      else ∃ n, plus (stretch (debt f i n) p) (stretch u n) < stretch (credit f i n) p := by
  rw [BoundAt,recorded g]
  by_cases a : t = 0 <;> by_cases b : hi (hi (hi (hi i))) = 0 <;>
    simp only [compareAt,a,ite_true,ite_false,credit,debt,top,baseCost,sign,exponent,
      lo_cp,hi_cp,b,ite_eq_right nz,stretch_add,stretch_assoc,
      zp,add_assoc,stretch_swap (lo (hi i)) p,stretch_swap (lo (hi (hi i))) p]

theorem bracket_order (g : Brackets f) (i n m : N M) :
    stretch (credit f i n) m ≤ stretch (top f i m) n ∧
    stretch (baseCost f i m) n ≤ stretch (debt f i n) m := by
  have a := stretch_mono (exponent i) (g.coherent (lo i) n m)
  have b := stretch_mono (exponent i) (g.coherent (lo i) m n)
  rw [stretch_swap _ m,stretch_swap _ n] at a b
  unfold credit top debt baseCost
  rw [stretch_add,stretch_add,stretch_add,stretch_add,stretch_swap (lo (hi i)) m,
    stretch_swap (lo (hi (hi i))) n]
  split <;> rw [zero_stretch,zero_stretch]
  · exact ⟨monoL _ a,refl _⟩
  exact ⟨refl _,monoL _ b⟩

theorem bracket_width (g : Brackets f) (i n : N M) :
    plus (top f i n) (debt f i n) ≤
      plus (plus (credit f i n) (baseCost f i n)) (pow (exponent i)) := by
  have v := stretch_mono (exponent i) (g.narrow (lo i) n)
  have e (a : N M) : S a = plus a 1 := by rw [show (1:N M) = S 0 from rfl,ps,p0]
  rw [e,stretch_add] at v
  unfold top debt credit baseCost
  rw [add_swap,add_swap (if sign i = 0 then stretch (lo _) _ else 0),
    add_assoc _ (plus (stretch _ _) _),comm (plus (stretch _ _) _),← add_assoc]
  split <;> simp only [p0,zp] <;> rw [add_assoc,← add_assoc _ (pow _)] <;> exact monoL _ v

theorem lower_at (g : Brackets f) (i u p : N M) :
    BoundAt (record f) i 1 u p ↔
    ∃ n, plus (stretch (debt f i n) p) (stretch u n) < stretch (credit f i n) p := by
  rw [test_at g.inside,ite_eq_right nz]

theorem upper_at (g : Brackets f) (i u p : N M) :
    BoundAt (record f) i 0 u p ↔
    ∃ n, stretch (top f i n) p < plus (stretch (baseCost f i n) p) (stretch u n) := by
  rw [test_at g.inside,ite_eq_left rfl]

theorem dilate (x n : N M) : stretch x (S (S n)) = four (stretch x n) := by
  rw [stretch_s,stretch_s]; rfl

theorem four_lt {x y : N M} (h : x < y) : four x < four y := by
  have l := stretch_lt (S (S 0)) h
  rwa [dilate,dilate,stretch_zero,stretch_zero] at l

theorem disjoint (g : Brackets f) (i x p : N M)
    (u : BoundAt (record f) i 1 x p) (v : BoundAt (record f) i 0 x p) : False := by
  obtain ⟨n,y⟩ := (lower_at g _ _ _).mp u
  obtain ⟨m,z⟩ := (upper_at g _ _ _).mp v
  have a := stretch_lt m y
  have b := stretch_lt n z
  rw [stretch_add,stretch_swap _ p,stretch_swap (credit _ _ _) p] at a
  rw [stretch_add,stretch_swap _ p,stretch_swap (baseCost _ _ _) p,stretch_swap x] at b
  have h := bracket_order g i n m
  exact nlt (monoL _ (stretch_mono _ h.2)) (trans (tll a (stretch_mono _ h.1)) b)

theorem located (g : Brackets f) (i x y p : N M) (l : x < y) :
    BoundAt (record f) i 1 x p ∨ BoundAt (record f) i 0 y p := by
  let n := S (plus (exponent i) p)
  rw [lower_at g,upper_at g]
  rcases total (stretch (credit f i n) p) (plus (stretch (debt f i n) p) (stretch x n)) with a|a
  · right
    refine ⟨n,?_⟩
    have h := stretch_mono p (bracket_width g i n)
    rw [stretch_add,stretch_add (plus _ _),stretch_add (credit _ _ _)] at h
    have z := ll h (monoL _ (monoL _ a))
    have d : stretch (pow (exponent i)) p < stretch 1 n := by
      unfold n pow
      rw [← stretch_assoc,stretch_s]
      have w := strictR (pow (plus (exponent i) p)) (pow_pos (plus (exponent i) p))
      rw [p0] at w
      exact w
    have c : plus (stretch x n) (stretch (pow (exponent i)) p) < stretch y n := by
      apply tll (strictR _ d)
      rw [← stretch_add,show (1:N M) = S 0 from rfl,ps,p0]
      exact stretch_mono _ (Sle.mpr l)
    rw [comm (stretch (top _ _ _) _),add_assoc,add_assoc,← add_assoc (stretch x n),
      comm (stretch x n),add_assoc] at z
    apply (split_lt _ _).resolve_right
    intro bad
    exact nlt (ll (monoR _ bad) z) (strictR _ (strictR _ c))
  exact .inl ⟨n,a⟩

theorem coordinates (g : Brackets f) : Coordinates (record f) := by
  constructor
  · intro i n
    rw [lower_at g,recorded g.inside]
    simp only [zero_stretch,p0]
    exact exists_congr fun _ => ⟨fun a => (split_lt _ _).resolve_right
      (fun h => nlt (stretch_mono _ h) a),stretch_lt _⟩
  · intro i h
    obtain ⟨j,t⟩ := (recorded g.inside _).mp h
    refine ⟨S j,(lower_at g _ _ _).mpr ⟨j,?_⟩⟩
    have v := stretch_mono (S j) (Sle.mpr t)
    have e (a : N M) : S a = plus a 1 := by rw [show (1:N M) = S 0 from rfl,ps,p0]
    rw [e,stretch_add] at v
    apply tll (strictR _ _) v
    have z := strictR (pow j) (pow_pos j)
    rw [p0] at z
    rw [stretch_s]
    exact z
  · intro i n x y h a
    obtain ⟨m,z⟩ := (lower_at g _ _ _).mp a
    exact (lower_at g _ _ _).mpr ⟨m,llt (monoR _ (stretch_mono _ h)) z⟩
  · intro i n x y h a
    obtain ⟨m,z⟩ := (upper_at g _ _ _).mp a
    exact (upper_at g _ _ _).mpr ⟨m,tll z (monoR _ (stretch_mono _ h))⟩
  · intro i t x n h
    rw [test_at g.inside] at h ⊢
    split at h <;> rename_i a <;> obtain ⟨m,z⟩ := h
    · rw [ite_eq_left a]
      exact ⟨m,by rw [dilate,dilate,shift_four,← four_add]; exact four_lt z⟩
    rw [ite_eq_right a]
    exact ⟨m,by rw [dilate,dilate,shift_four,← four_add]; exact four_lt z⟩
  · exact disjoint g
  exact located g

end RR.Internal.Chart

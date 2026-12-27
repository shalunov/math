import A21Radix

/-! Reverse or forward observation with an unknown phase and jitter.
A forecast may choose among a finite set of target cells, each with
its own direction, observed rank, displacement and responses. -/
noncomputable section
open Function Equiv
namespace ToralAbC.Nested.Descent.Mixed
variable {s M c : ℕ}

theorem digit_congr {r : Fin M} {u v : Clock s M c}
    (seen : pattern r u = pattern r v) :
    u.val / place s c r ≡ v.val / place s c r [MOD s] := by
  have he := congrArg Fin.val seen
  rw [formula,formula] at he
  exact he

theorem near_quotients {d a b i j : ℕ} (hd : 0 < d)
    (h : a + d*i < b + d*j + d) :
    a/d + i ≤ b/d + j + 1 := by
  have h' : (a + d*i) / d ≤ (b + d*j + d) / d := Nat.div_le_div_right h.le
  rw [Nat.add_mul_div_left _ _ hd, Nat.add_div_right _ hd,
    Nat.add_mul_div_left _ _ hd] at h'
  exact h'

theorem two_colour {r : Fin M} {x y u v : Clock s M c} (hs : 2 ∣ s)
    (h : Apart r x y) (seen : pattern r u = pattern r v)
    (col : (pattern r x).val % 2 = (pattern r y).val % 2)
    (lo : u.val + y.val < v.val + x.val + place s c r)
    (hi : v.val + x.val < u.val + y.val + place s c r) : x = y := by
  have hd : 0 < place s c r := Nat.mul_pos (Nat.zero_lt_of_lt (unpack x).2.isLt)
    (Nat.pow_pos (Nat.zero_lt_of_lt (pattern r x).isLt))
  have hx := balance h
  have h₁ := near_quotients (a:=u.val) (b:=v.val)
    (i:=(pattern r y).val) (j:=(pattern r x).val) hd (by omega)
  have h₂ := near_quotients (a:=v.val) (b:=u.val)
    (i:=(pattern r x).val) (j:=(pattern r y).val) hd (by omega)
  have hm := digit_congr seen
  have hp : u.val / place s c r ≡ v.val / place s c r [MOD 2] := hm.of_dvd hs
  unfold Nat.ModEq at hp
  have he : u.val / place s c r + (pattern r y).val =
      v.val / place s c r + (pattern r x).val := by omega
  have hxy := (hm.add_left_cancel (congrArg (· % s) he)).eq_of_lt_of_lt
    (pattern r y).isLt (pattern r x).isLt
  rw [hxy] at hx
  exact Fin.ext (Nat.add_right_cancel hx)

def Close (rev : Bool) (d : ℕ) (x y u v : ℕ) : Prop :=
  if rev then u + x < v + y + d ∧ v + y < u + x + d
  else u + y < v + x + d ∧ v + x < u + y + d

theorem signed_recover {r : Fin M} {x y u v : Clock s M c} (hs : 2 ∣ s)
    (h : Apart r x y) (seen : pattern r u = pattern r v)
    (col : (pattern r x).val % 2 = (pattern r y).val % 2)
    {rev : Bool} (near : Close rev (place s c r) x.val y.val u.val v.val) : x = y := by
  cases rev with
  | false => exact two_colour hs h seen col near.1 near.2
  | true => exact two_colour hs h seen.symm col near.2 near.1

variable {κ : Type} [Fintype κ] {ι : Type}

/-- All recorded coordinates and the copy index, before any local decoding. -/
def observe (src : ι → Fin M) (x : Clock s M c) : Fin c × (ι → Fin s) :=
  ((unpack x).2,fun i => pattern (src i) x)

/-- A finite family of forecasters can even use a different decision
function per target cell. The successful crop need not be an interval. -/
theorem hit_bound (hs : 2 ∣ s) (src : ι → Fin M) (dst : κ → Fin M)
    (rev : κ → Bool) (E : Finset (Clock s M c))
    (cell : E → κ) (target : E → Clock s M c)
    (guess : κ → Fin c × (ι → Fin s) → Fin s)
    (near : ∀ x y : E, cell x = cell y →
      Close (rev (cell x)) (place s c (dst (cell x))) x.val.val y.val.val
        (target x).val (target y).val)
    (hit : ∀ x : E, pattern (dst (cell x)) (target x) = guess (cell x) (observe src x.val))
    (absent : ∀ x : E, ∀ i, src i ≠ dst (cell x)) :
    E.card * s ≤ Fintype.card κ * 2 * (s^M*c) := by
  let colour (x : E) : Fin 2 :=
    ⟨(pattern (dst (cell x)) x.val).val % 2,Nat.mod_lt _ (by decide)⟩
  let f : E × Fin s → (κ × Fin 2) × Clock s M c := fun p =>
    ((cell p.1,colour p.1),changeDigit (dst (cell p.1)) p.1.val p.2)
  have hf : Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    have ha : (cell x,colour x) = (cell y,colour y) := (Prod.mk.inj he).1
    have hb : changeDigit (dst (cell x)) x.val i = changeDigit (dst (cell y)) y.val j :=
      (Prod.mk.inj he).2
    obtain ⟨hc,hcol⟩ := Prod.mk.inj ha
    have hcol' := congrArg Fin.val hcol
    simp only [colour,← hc] at hcol'
    rw [← hc] at hb
    have h := apart_of_change hb
    have ho : observe src x.val = observe src y.val :=
      Prod.ext h.1 (funext fun l => other h (absent x l))
    have hh := hit y
    rw [← hc,← ho] at hh
    have xy := signed_recover hs h ((hit x).trans hh.symm) hcol' (near x y hc)
    refine Prod.ext (Subtype.ext xy) ?_
    exact (changed _ x.val i).symm.trans ((congrArg (pattern (dst (cell x))) hb).trans
      (changed _ y.val j))
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Clock] using
    Fintype.card_le_of_injective f hf

end ToralAbC.Nested.Descent.Mixed

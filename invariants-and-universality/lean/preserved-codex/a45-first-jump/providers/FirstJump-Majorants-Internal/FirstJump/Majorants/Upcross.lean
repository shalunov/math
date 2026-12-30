import FirstJump.Majorants.Trading
/-! Backward fair counts and an explicit internal upcrossing cover. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Majorants.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal Computes Consumer Chart Rounding Energy Cubical
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {X Y : Γ → Real M}
variable {m n x y z w a c h d l r s t p q : N M} {E b U Z α β : Real M} {f g : Fn M}

variable {P : Real M → Prop} {F : N M → Real M → N M}

def Numeric (F : N M → Real M → N M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {X : Γ → Real M}, Num A i → RV A X →
    Num A (fun z => F (i z) (X z))

def Super (F : N M → Real M → N M) :=
  ∀ (m : N M) (a x y : Real M), Agree a x m → Agree a y m → bit x m = 0 → bit y m = 1 →
    plus (F (S m) x) (F (S m) y) ≤ ev (S (F m a))

theorem leaf_one (e : P α) (m : N M) : Reading.amt P α m m = 1 := by
  apply Card.value
  apply Card.one (a:=Cyl α m)
  intro w
  exact ⟨fun ⟨_,v,h,_⟩ => v.trans (cyl_eq h).symm,
    fun r => ⟨_,r,(fun _ _ => rfl),e⟩⟩

theorem backward_count (R : Region M P) (L : Local n P) (u : Numeric F) (v : Super F)
    (e : ∀ x, P x → pow d ≤ F n x) (x : Real M) (b : plus m t = n) :
    stretch (Reading.amt P x m n) d ≤ stretch (plus (F m x) t) t := by
  apply D.ind (r:=fun t => ∀ (m : N M) (x : Real M), plus m t = n →
    stretch (Reading.amt P x m n) d ≤ stretch (plus (F m x) t) t) _ _ _ t m x b
  · apply D.allN
    apply D.allR
    let i := (Num.norm (V.root M)).up.up
    let j := (Num.norm (V.last (base M))).up
    let x := RV.view (V.last (base M).up)
    exact ((j.add i).eq (Num.const _)).imp
      ((stretchD (Reading.amtD R x j (Num.const _)) (Num.const _)).le
        (stretchD ((u j x).add i) i))
  · intro m x h
    rw [p0] at h
    subst m
    rw [stretch_zero,p0]
    by_cases p : P x
    · rw [leaf_one p]
      exact e _ p
    rw [Reading.zero (fun y z a => p (L y x (fun j l => (z j l).symm) a)),zero_stretch]
    exact zle _
  intro t ih m x h
  rw [ps,← sp] at h
  obtain ⟨a,y,r⟩ := Exit.bit_split x m 0 (.inl rfl)
  obtain ⟨b,z,s⟩ := Exit.bit_split x m 1 (.inr rfl)
  have l : S m ≤ n := ll (leP _ _) (.inl h)
  rw [Reading.split l y z r s R L,stretch_add]
  apply ll (sum_mono (ih _ a h) (ih _ b h))
  rw [← stretch_add,add_swap,stretch_s,← stretch_add,ps,← sp,add_swap (S (F m x)) t]
  exact stretch_mono _ (monoL _ (v _ _ _ _ y z r s))

def Excess (g : Fn M) (h q a k n : N M) (x : Real M) :=
  pow (S (plus q k)) ≤ lo (state g h q a x n)

theorem excessD (v : Inside g) (h q a : N M) (u : Num A i) (w : Num A j) (x : RV A X) :
    D A (fun z => Excess g h q a (i z) (j z) (X z)) :=
  (stretchD (Num.const 1) ((Num.const q).add u).s).le
    (stateD (FnV.fixed v) (Num.const h) (Num.const q) (Num.const a) x w).lo

theorem capital_numeric (v : Inside g) (h q a s : N M) :
    Numeric (fun m x => capital g h q a s x m) := by
  intro Γ A i X m x
  let c := stateD (FnV.fixed v) (Num.const h) (Num.const q) (Num.const a) x m
  exact (stretchD c.lo (Num.const _)).add
    (Num.cond (c.hi.eq (Num.const _)) (Num.const _) (quoteD (FnV.fixed v) (Num.const _)
      x m (Num.const _)).lo)

theorem excess_local (v : Inside g) (h q a k n : N M) : Local n (Excess g h q a k n) := by
  intro x y e u
  rwa [Excess,← state_local v h q a e]

theorem excess_count (v : Brackets g) (u : Coherent g) (h : N M)
    (r : a ≤ pow q) (k n : N M) : stretch (size (Excess g h q a k n) n) k ≤ pow n := by
  let d := S (plus q k)
  let s := plus d n
  let P := Excess g h q a k n
  have p : Region M P := fun x => excessD v.inside _ _ _ (Num.const _) (Num.const _) x
  have z (x : Real M) (e : P x) : pow s ≤ capital g h q a n x n := by
    rw [show s = plus d n from rfl,pow,stretch_assoc]
    exact ll (stretch_mono n e) (leP _ _)
  let b := Listing.blank M
  have y := backward_count (F:=fun m x => capital g h q a n x m) p (excess_local v.inside _ _ _ _ _)
    (capital_numeric v.inside h q a n) (fun _ _ _ _ e j r s => capital_step v u _ _ _ _ e j r s)
    z b (zp n)
  simp only [Reading.root,capital,state_zero v.inside,lo_cp,hi_cp,zero_stretch,zp,ite_true] at y
  have c : plus (stretch a n) n ≤ pow (S (plus q n)) := by
    rw [pow,stretch_s,stretch_assoc]
    exact sum_mono (stretch_mono _ r) (by rw [← stretch_assoc];exact ll (leQ q n) (.inr (depth_large (plus q n))))
  have j := ll y (stretch_mono n c)
  have t : s = plus k (S (plus q n)) := by
    unfold s d
    rw [sp,ps,comm q k,add_assoc]
  rw [t,stretch_assoc,scaled_pow] at j
  exact cancel_stretch j

end FirstJump.Majorants.Internal

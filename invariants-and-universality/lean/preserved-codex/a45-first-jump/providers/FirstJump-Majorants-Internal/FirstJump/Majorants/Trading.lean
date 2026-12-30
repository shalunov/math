import FirstJump.Majorants.Closed
/-! Internal upcrossing argument. The low and high thresholds use disjoint
dyadic tests. Positions and the number of sales are coded by a single pair. -/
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

variable {lev : Fn M} {X₀ Y₀ : Real M}

def quote (g : Fn M) (h : N M) (x : Real M) (i q : N M) := g (cp (slot h x i) q)
def Buy (g : Fn M) (h q a : N M) (x : Real M) (i : N M) :=
  hi (quote g h x i q) ≤ a
def Sell (g : Fn M) (h q a : N M) (x : Real M) (i : N M) :=
  a < lo (quote g h x i q)

def trade (g : Fn M) (h q a : N M) (x : Real M) (i c : N M) :=
  if hi c = 0 then
    if Buy g h q a x i then cp (lo c) 1 else c
  else if Sell g h q a x i then cp (S (lo c)) 0 else c

def state (g : Fn M) (h q a : N M) (x : Real M) (i : N M) :=
  iter (cp 0 0) (trade g h q a x) i

def capital (g : Fn M) (h q a s : N M) (x : Real M) (i : N M) :=
  let c := state g h q a x i
  plus (stretch (lo c) s) (if hi c = 0 then stretch a s else lo (quote g h x i (plus q s)))

theorem quoteD {G : Γ → Fn M} (v : FnV A G) (d : Num A i) (x : RV A X)
    (n : Num A j) (p : Num A k) :
    Num A (fun z => quote (G z) (i z) (X z) (j z) (k z)) :=
  v.call ((d.cp (cylD x n)).cp p)

theorem stateD {G : Γ → Fn M} {l : Γ → N M} (v : FnV A G)
    (h : Num A i) (q : Num A j) (a : Num A k) (x : RV A X) (n : Num A l) :
    Num A (fun z => state (G z) (i z) (j z) (k z) (X z) (l z)) := by
  apply Num.iter (s:=fun z => trade (G z) (i z) (j z) (k z) (X z)) (Num.const _) n
  let c := Num.norm (V.last A.up)
  let r := quoteD v.up.up h.up.up x.up.up (Num.norm (V.last A)).up q.up.up
  exact Num.cond (c.hi.eq (Num.const _)) (Num.cond (r.hi.le a.up.up) (c.lo.cp (Num.const _)) c)
    (Num.cond (a.up.up.lt r.lo) (c.lo.s.cp (Num.const _)) c)

theorem trade_step (v : Inside g) (h q a : N M) (x : Real M) : Step (trade g h q a x) := by
  intro Γ A i j n c
  let r := quoteD (FnV.fixed v) (Num.const h) (RV.const x) n (Num.const q)
  exact Num.cond (c.hi.eq (Num.const _)) (Num.cond (r.hi.le (Num.const a)) (c.lo.cp (Num.const _)) c)
    (Num.cond ((Num.const a).lt r.lo) (c.lo.s.cp (Num.const _)) c)

theorem state_zero (v : Inside g) (h q a : N M) (x : Real M) :
    state g h q a x 0 = cp 0 0 := iter_zero _ (trade_step v _ _ _ _)

theorem state_step (v : Inside g) (h q a : N M) (x : Real M) (i : N M) :
    state g h q a x (S i) = trade g h q a x i (state g h q a x i) :=
  iter_succ _ (trade_step v _ _ _ _) _

theorem state_local (v : Inside g) (h q a : N M) (e : Agree α β m) :
    state g h q a α m = state g h q a β m := by
  apply D.ind (r:=fun i => i ≤ m → state g h q a α i = state g h q a β i) _ _ _ m (refl _)
  · let t := Num.norm (V.root M)
    let s (x : Real M) := stateD (FnV.fixed v) (Num.const h) (Num.const q) (Num.const a)
      (RV.const x) t
    exact (t.le (Num.const _)).imp ((s α).eq (s β))
  · intro _
    rw [state_zero v,state_zero v]
  intro i u l
  have s := ll (.inr (next i)) l
  simp only [state_step v,trade,Buy,Sell,quote,slot,u s,cyl_eq (e.mono s)]
  rfl

theorem child_state (v : Inside g) (h q a : N M) (e : Agree α β m) :
    state g h q a β (S m) = trade g h q a α m (state g h q a α m) := by
  simp only [state_step v,trade,Buy,Sell,quote,slot,state_local v h q a e,cyl_eq e]
  rfl

theorem cross_price (v : Brackets g) (h : N M) (x : Real M) (m q s : N M) :
    lo (quote g h x m (plus q s)) ≤ stretch (hi (quote g h x m q)) s ∧
    stretch (lo (quote g h x m q)) s ≤ hi (quote g h x m (plus q s)) := by
  have r := v.coherent (slot h x m) (plus q s) q
  have l := v.coherent (slot h x m) q (plus q s)
  rw [stretch_assoc _ q s,stretch_swap _ q s] at r l
  exact ⟨cancel_stretch r,cancel_stretch l⟩

theorem capital_step (v : Brackets g) (u : Coherent g) (h q a s : N M)
    (r : Agree α X₀ m) (t : Agree α Y₀ m) (x : bit X₀ m = 0) (y : bit Y₀ m = 1) :
    plus (capital g h q a s X₀ (S m)) (capital g h q a s Y₀ (S m)) ≤
      ev (S (capital g h q a s α m)) := by
  have z := (u h α X₀ Y₀ m r t x y).2 (plus q s)
  have d := v.narrow (slot h α m) (plus q s)
  have b := cross_price v h α m q s
  simp only [capital,child_state v.inside h q a r,child_state v.inside h q a t,trade]
  by_cases c : hi (state g h q a α m) = 0
  · simp only [c,ite_true]
    by_cases buy : Buy g h q a α m
    · simp only [buy,ite_true,lo_cp,hi_cp,ite_eq_right nz,ev]
      rw [add_swap,← ps,add_swap _ (S (stretch a s))]
      exact monoR _ (ll z (sum_mono
        (ll d (monoS (ll b.1 (stretch_mono _ buy))))
        (ll d (monoS (ll b.1 (stretch_mono _ buy))))))
    simp only [buy,ite_false,c,ite_true]
    exact sum_mono (.inr (next _)) (.inr (next _))
  simp only [c,ite_false]
  by_cases sell : Sell g h q a α m
  · simp only [sell,ite_true,lo_cp,hi_cp,up_unit,ev]
    rw [add_assoc _ (pow s) (stretch a s),comm (pow s),← up_unit,← ps]
    have l := ll (stretch_mono s (Sle.mpr sell)) (ll b.2 d)
    exact sum_mono (monoR _ l) (monoR _ l)
  simp only [sell,ite_false,c,ev]
  rw [add_swap,← ps,add_swap _ (S (lo (quote g h α m (plus q s))))]
  exact monoR _ (ll z (sum_mono d d))

end FirstJump.Majorants.Internal

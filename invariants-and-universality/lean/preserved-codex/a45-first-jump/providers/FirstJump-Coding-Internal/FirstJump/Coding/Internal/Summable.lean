import FirstJump.Coding.Internal.Conditional
import RR.ModelIncrement
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Coding.Internal
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4200
variable {s f : Fn M} {x y r t R : Real M} {n m d i j l k : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}
open IU8114 RR.Internal RR.Internal.Rounding
variable {a b c e p q u z w B : N M} {g h : Fn M}
variable {P Q : N M → Prop} {G : Γ → Fn M}
variable {H : N M → Real M → N M → Fn M}
variable {Z : N M → Real M} {Z' : Γ → N M → Real M}

def fromIndex (f : Fn M) (p i : N M) := if i < p then 0 else f i

theorem tail_in (v : Inside f) (p : N M) : Inside (fromIndex f p) :=
  let i := Num.norm (V.root M)
  graph_exists (Num.cond (i.lt (Num.const p)) (Num.const 0) ((FnV.fixed v).call i))

theorem geometric (v : Inside f) (p : N M) (l : p < m)
    (h : ∀ i, i < m → stretch (f i) i ≤ B) :
    stretch (accum (fromIndex f p) m) p ≤ ev B := by
  have u := tail_in v p
  have g : Inside (accum (fromIndex f p)) :=
    graph_exists (accumD u (Num.norm (V.root M)))
  apply Consumer.telescope g (Sle.mpr l)
  · have z : accum (fromIndex f p) p = 0 := by
      have e := sum_eq (n:=p) u (const_in 0) (fun _ a => ite_eq_left a)
      have t : accum (fun _ => (0:N M)) p = 0 := by
        change times 0 p = _
        rw [times_comm,times_zero]
      exact e.trans t
    rw [accum_s u,z,zp,fromIndex,ite_eq_right (ir p),stretch_s]
    exact sum_mono (h p l) (h p l)
  intro i hi im
  rw [accum_s u,fromIndex,ite_eq_right (nlt (le_of_lt (Sle.mp hi))),stretch_add,stretch_s (f i)]
  exact monoR _ (sum_mono (h _ im) (h _ im))

def rescale (H : N M → Real M → N M → Fn M) (n q B d : N M) :=
  stretch (drift H d n q) (cut B (width (plan H) d))

theorem rescale_in (a : GridDef H) (n q B : N M) : Inside (rescale H n q B) :=
  let d := Num.norm (V.root M)
  let j := ((FnV.fixed (clock a).inside).call d).hi.lo
  graph_exists (stretchD (driftD a d (Num.const n) (Num.const q)) ((Num.const B).cut j))

theorem width_bound (a : Clock s) (h : d < m) : width s d ≤ pos s m :=
  ll (leQ _ _) (a.past _ _ h)

theorem rescale_bound (a : Majorant H) (n : N M) (l : d < m) :
    Later fun q => stretch (rescale H n q (pos (plan H) m) d) d ≤
      stretch (mass q) (pos (plan H) m) := by
  apply (drift_bound a d n).map
  intro q hq
  obtain ⟨k,e⟩ := apart (width_bound (clock a.internal) l)
  rw [rescale,e,Exit.cut_plus,stretch_swap,stretch_assoc]
  exact stretch_mono _ hq

def tailCost (H : N M → Real M → N M → Fn M) (n p m q : N M) :=
  accum (fromIndex (rescale H n q (pos (plan H) m)) p) m

/-- An internal geometric tail estimate. For *every* internal end point
m > p the finite sum of mean absolute conditional drifts from p to m-1
is at most 2/2^p in the common grid limit. -/
theorem summable (a : Majorant H) (n : N M) (l : p < m) :
    Later fun q => stretch (tailCost H n p m q) p ≤ ev (stretch (mass q) (pos (plan H) m)) := by
  let b := pos (plan H) m
  have g : Later fun q => ∀ d, d < m → stretch (rescale H n q b d) d ≤ stretch (mass q) b := by
    apply finite_later (P:=fun d q => stretch (rescale H n q b d) d ≤ stretch (mass q) b)
    · intro Γ A I J d q
      let j := ((FnV.fixed (clock a.internal).inside).call d).hi.lo
      exact (stretchD (stretchD (driftD a.internal d (Num.const n) q)
        ((Num.const b).cut j)) d).le (stretchD (massD q) (Num.const b))
    exact fun _ e => rescale_bound a n e
  exact g.map fun q h => geometric (rescale_in a.internal n q b) p l h

theorem prefix_fixed (a : Clock s) (r t : Real M) (h : k ≤ d) (i : N M) :
    Agree (join r t) (join r (extTape t (pos s d) (width s d) i)) k :=
  joinAgree (fun _ _ => rfl) ((ext_pre t _ _ _).mono (ll h (.inr (a.high d))))

theorem uniform_draw (a : Majorant H) (d : N M) (t : Real M) :
    OneOne (fun i => draw (plan H) (extTape t (pos (plan H) d) (width (plan H) d) i) d)
      (pow (width (plan H) d)) := by
  intro i j hi hj e
  dsimp only [draw] at e
  rw [ext_read t _ hi,ext_read t _ hj,table_plan,table_read _ hi,table_read _ hj] at e
  rw [width_plan] at hi hj
  exact (chosen_spec a d (pastRows H d)).1 i j hi hj e

end FirstJump.Coding.Internal

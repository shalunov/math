import IU873Low
/-! Input-specific oracle computation, padded with a third symbol from
the first undefined bit onwards. The least valid record fixes an evaluation
order even on codes for which a total execution does not exist. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU873.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6500000
set_option maxRecDepth 4800
variable {o : Fn M} {a b c d e f g : Fn M}
variable {Γ : Type u} {A : Ctx M Γ} {i j k t v w : Γ → N M} {x : Γ → Real M}


def accepts (z : Real M) (p i r : N M) :=
  hi p < lo (lo p) ∧ Valid (bit z) (lo p) r (lo (lo p)) ∧ avail r (hi p) i

def Defined (z : Real M) (p i : N M) := ∃ r, accepts z p i r
def first (z : Real M) (p i : N M) := minim (accepts z p i)
def digit (z : Real M) (p i : N M) := bool (tag (first z p i) (hi p) i)
def RunsThrough (z : Real M) (p i : N M) := ∀ j, j ≤ i → Defined z p j
def padded (z : Real M) (p i : N M) :=
  if RunsThrough z p i then digit z p i else S 1

theorem acceptsD (u : RV A x) (v : Num A i) (l : Num A j) (r : Num A k) :
    D A (fun t => accepts (x t) (i t) (j t) (k t)) := by
  unfold accepts Valid line unary binary recurrence recArg preArg findZero select tag avail
  dsimp only
  jl
  exact u.up.up

theorem definedD (u : RV A x) (v : Num A i) (l : Num A j) :
    D A (fun t => Defined (x t) (i t) (j t)) := by
  apply D.exN
  exact acceptsD u.up v.up l.up (Num.norm (V.last _))

theorem throughD (u : RV A x) (v : Num A i) (l : Num A j) :
    D A (fun t => RunsThrough (x t) (i t) (j t)) := by
  apply D.allN
  let a := Num.norm (V.last A)
  exact (a.le l.up).imp (definedD u.up v.up a)

theorem paddedD (u : RV A x) (v : Num A i) (l : Num A j) :
    Num A (fun t => padded (x t) (i t) (j t)) := by
  let r := minD (P:=fun t => accepts (x t) (i t) (j t))
    (acceptsD u.up v.up l.up (Num.norm (V.last A)))
  exact Num.cond (throughD u v l) ((r.look v.hi).look l).bool (Num.const _)

theorem padded_inside (z : Real M) (p : N M) : Inside (padded z p) :=
  graph_exists (paddedD (RV.const _) (Num.const _) (Num.norm (V.root M)))

theorem first_spec {z : Real M} {p i : N M} (h : Defined z p i) :
    IU823FO.Machine.Smallest (accepts z p i) (first z p i) :=
  min_spec (P:=accepts z p i) (fun v => acceptsD (RV.const _) (Num.const _) (Num.const _) v) h

theorem padding {z : Real M} {p i : N M} (h : ¬ Defined z p i)
    (j : N M) (l : i ≤ j) : padded z p j = S 1 :=
  ite_eq_right (fun r => h (r _ l))

theorem pad_binary {z : Real M} {p i : N M} {y : Real M}
    (h : padded z p i = bit y i) : RunsThrough z p i := by
  apply byContradiction
  intro t
  rw [padded,ite_eq_right t,bit] at h
  split at h
  · exact ir _ (h ▸ next (1 : N M))
  · exact sn _ h

theorem padded_complete {y z : Real M} (h : TLe y z) :
    ∃ p, ∀ i, padded z p i = bit y i := by
  obtain ⟨q,k,F,l,c,v⟩ := execution_code (bitIn z) h
  let p := cp q k
  have u (i) : Defined z p i := by
    obtain ⟨r,d,t⟩ := complete (bitIn z) c (S i)
    exact ⟨r,by simp only [accepts,p,lo_cp,hi_cp]; exact ⟨l,t r (fun _ _ => rfl),Sle.mp (d k l).1⟩⟩
  refine ⟨p,fun i => ?_⟩
  have d := (first_spec (u i)).1
  have eq : tag (first z p i) (hi p) i = bit y i := by
    have e := d.2
    rw [show lo p = q from lo_cp _ _,show hi p = k from hi_cp _ _] at e
    rw [show hi p = k from hi_cp _ _,sound c e.1 _ l _ e.2,v]
  rw [padded,ite_eq_left (show RunsThrough z p i from fun j _ => u j),digit,eq,bit_bool]

end IU873.Machine

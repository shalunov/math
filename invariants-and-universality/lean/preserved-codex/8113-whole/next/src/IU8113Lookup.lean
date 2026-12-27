import IU8113Union

open IU16410 IU823FO IU821FO IU8111 Classical
noncomputable section
namespace IU8113
universe u
variable {M : Model.{u}} {F I : M.obj}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000


variable {f : Fn M} {H G : M.obj} {b U : Real M}

def Lookup (M : Model.{u}) (P : N M → Prop) (z : N M) :=
  if P z then (0:N M) else 1

theorem lookup_in {P : N M → Prop} (d : LocalPred M P) : Inside (Lookup M P) :=
  graph_exists (Num.cond (d (Num.norm (V.root M))) (Num.const _) (Num.const _))

theorem lookup_eq (P : N M → Prop) (z : N M) : Lookup M P z = 0 ↔ P z := by
  unfold Lookup
  split
  next g => exact iff_of_true rfl g
  next g => exact iff_of_false nz g

def TestTicket (M : Model.{u}) (G : M.obj) (t : N M) :=
  Ticket M G (lo (lo t)) (hi (lo t)) (lo (hi t)) (hi (hi t))

theorem testTicketD (G : M.obj) : LocalPred M (TestTicket M G) := by
  intro Γ A i u
  let k := u.lo.lo
  let v := u.lo.hi
  let a := v.hi.hi.hi
  let m := v.hi.hi.lo
  exact (reachesD (entryD (V.const G) u.hi.lo) (Num.const _) k v.lo v.hi.lo).and
    ((capD (entryD (V.const G) u.hi.hi) m a).and
      ((stretchD a.s k).le (stretchD v.lo.s m)))

theorem ticket_search (c : Computes (bit b) (Lookup M (TestTicket M G)))
    (t : Computes (bit b) f) (s : Summable M H) (v : Blend M H f U)
    (p : ∀ w, Partial M H w (entry M G w))
    (r : ¬∃ k a, FloorAt U k a ∧ Cap U k a) : Named b U := by
  let id' := Computes.ident (o:=bit b)
  let m := fun k => minim (attempt M G f k)
  let x := fun u : N M => cp u (cp (tab (lo (hi (hi u))) f) (tab (lo (hi (hi (hi u)))) f))
  have y : Computes (bit b) x :=
    id'.pair (((id'.right.right.left).tab (r:=fun _ => f) (t.ap id'.right)).pair
      ((id'.right.right.right.left).tab (r:=fun _ => f) (t.ap id'.right)))
  have a (k j : N M) : Lookup M (TestTicket M G) (x (cp k j)) = 0 ↔ attempt M G f k j := by
    simp only [lookup_eq,TestTicket,x,lo_cp,hi_cp,attempt]
  have e (k : N M) : Machine.Smallest (attempt M G f k) (m k) := by
    apply min_spec _ (ticket_exists t.1 v p r k)
    intro Γ A i u
    exact (((FnV.fixed (c.ap y).1).call ((Num.const k).cp u)).eq (Num.const 0)).congr
      (fun _ => a _ _)
  have z : Computes (bit b) m := (c.ap y).search
    (fun k => ⟨(a _ _).mpr (e k).1,fun j l g => (e k).2 j l ((a _ _).mp g)⟩)
  exact ⟨_,z.left,fun k => ticket_sound s t.1 v p (e k).1⟩

def Snap (M : Model.{u}) (G : M.obj) (w : N M) :=
  cp (cell (entry M G w) (lo w)) (charge (entry M G w) 0 (lo w))

theorem snap_in (G : M.obj) : Inside (Snap M G) := by
  let n := Num.norm (V.root M)
  let t := entryD (V.const G) n
  exact graph_exists ((cellNum t n.lo).cp (chargeD t (Num.const 0) n.lo))

theorem snap_ce (c : Computes (bit b) (Snap M G)) (t : Computes (bit b) f)
    (v : Blend M H f U) (p : ∀ w, Partial M H w (entry M G w)) : CE b U := by
  let z := Computes.ident (o:=bit b)
  refine ⟨_,c.ap (z.tab (r:=fun _ => f) (t.ap z.right)),fun n => ?_⟩
  simp only [Snap,lo_cp,hi_cp,lo_tab]
  have e := funext fun x => propext (partial_exact t.1 v n (p _ ) x)
  exact ⟨by rw [← e]; exact cell_spec _ _,charge_eq t.1 v _ (p _)⟩

theorem aggregate (ad : AD M) (s : Summable M H) :
    ∃ a : Real M, ∀ b, TLe a b → ∀ f : Fn M, Computes (bit b) f →
      ∃ U : Real M, Enumerates b U ∧ ComputableMass b U ∧ Cap U 1 1 ∧
        ∀ i x, OpenAt (entry M H (cp i (f i))) 0 x → OpenAt U 0 x := by
  obtain ⟨G,p⟩ := partials ad H
  let u := Lookup M (TestTicket M G)
  refine ⟨join (code u) (code (Snap M G)),fun b t f c => ?_⟩
  obtain ⟨U,v⟩ := blend_open H c.1
  have y := codeRead (snap_in G) ((join_r _ _).trans t)
  refine ⟨U,ce_enumerates (snap_ce y c v p),(mass_iff _ _).mp ?_,blend_cap s c.1 v,blend_covers v⟩
  by_cases r : ∃ k a, FloorAt U k a ∧ Cap U k a
  · obtain ⟨_,_,l,w⟩ := r
    exact dyadic_named b l w
  exact ticket_search (codeRead (lookup_in (testTicketD G)) ((join_l _ _).trans t)) c s v p r

end IU8113

import IU891Gates
import IU881Index
import J821Final

/-! Readout for the last category coordinate. Unsupported lower-cone
    outputs are replaced by the representative itself, so every entry
    still has the prescribed degree. The left inverse to the translated
    join has at most two possible preimages of any real. -/
open IU823FO IU881 Classical
open IU882 (Comeager cls oddPart)
open IU821FO (Borel Dense Rel AllOpen)
noncomputable section
namespace IU891.RandomSection
universe u
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
variable {M : Model.{u}} {g G : M.obj} {C D b x y z : Real M}
variable {Γ : Type u} {A : Ctx M Γ} {v u : Γ → Real M} {k : Γ → N M}

def enum (x : Real M) (i : N M) :=
  if degree (downReal M x i) = degree x then downReal M x i else x

theorem enum_degree (x : Real M) (i : N M) : degree (enum x i) = degree x := by
  unfold enum
  split <;> first | assumption | rfl

theorem enum_all (e : degree y = degree x) : ∃ i, enum x i = y := by
  obtain ⟨i,eq⟩ := down_surj ((degree_eq _ _).mp e).1
  exact ⟨i,by rw [enum,eq,ite_eq_left e]⟩

theorem enumV (hv : RV A v) (hi : Num A k) : RV A (fun a => enum (v a) (k a)) := by
  have d := downV hv hi
  have e := (V.degree d).eq (V.degree hv)
  have t := V.ite e d.v hv.v
  have r := RV.view t
  refine (show (fun a => enum (v a) (k a)) =
    (fun a => view M (if degree (downReal M (v a) (k a)) = degree (v a)
      then (downReal M (v a) (k a)).v else (v a).v)) from ?_) ▸ r
  funext a
  unfold enum
  split <;> exact (view_eq _).symm

def pull (b x : Real M) := if join b (oddPart x) = x then oddPart x else x

theorem pull_join (b z : Real M) : pull b (join b z) = z := by
  have e : oddPart (join b z) = z := by
    have h := Computes.self (bitIn (join b z))
    have i := Computes.ident (o:=bit (join b z))
    apply Real.by_bit
    intro n
    exact ((h.ap (i.add i).succ).1.bit_tape n).trans
      ((bit_bool _ _).trans (join_spec _ _ n).2)
  rw [pull,e,ite_eq_left rfl]

theorem pull_fiber (e : pull b x = y) : x = y ∨ x = join b y := by
  unfold pull at e
  split at e
  · exact .inr (by rw [← e]; exact Eq.symm (by assumption))
  · exact .inl e

theorem oddV (hv : RV A v) : RV A (fun a => oddPart (v a)) := by
  apply FnV.tape
  have n := Num.norm (V.last A)
  exact hv.up.bit.call (n.add n).s

theorem pullV (hu : RV A u) (hv : RV A v) : RV A (fun a => pull (u a) (v a)) := by
  have d := oddV hv
  have t := V.ite ((joinV hu d).v.eq hv.v) d.v hv.v
  have r := RV.view t
  suffices eq : (fun a => pull (u a) (v a)) =
      (fun a => view M (if (join (u a) (oddPart (v a))).v = (v a).v
        then (oddPart (v a)).v else (v a).v)) by rw [eq]; exact r
  funext a
  unfold pull
  by_cases e : join (u a) (oddPart (v a)) = v a
  · rw [ite_eq_left e,ite_eq_left (congrArg Real.v e),view_eq]
  · rw [ite_eq_right e,ite_eq_right (fun h => e (Real.ext h)),view_eq]

def eval (G : M.obj) (z : Real M) := view M (read M G z.v)

theorem eval_rel (h : Borel G C) (z : Real M) : Rel G z (eval G z) := by
  obtain ⟨r,e⟩ := h.2.1 z
  have eq : read M G z.v = r.v := by
    apply pick_spec (p:=M.atPair G z.v) e
    intro a ha
    obtain ⟨s,t,op,_⟩ := (h.1 _).mp ha
    obtain ⟨es,et⟩ := op_inj (M:=M) op
    rw [et]
    apply h.2.2 z t r _ e
    unfold Rel; rw [← et]; exact ha
  rw [eval,eq,view_eq]
  exact e

theorem selector (ad : AD M) (hg : Maps M (IU882.Q M) (degrees M) g) :
    ∃ G : M.obj, ∃ C D : Real M, Borel G C ∧ Dense D ∧
      ∀ z, AllOpen D z → degree (eval G z) = read M g (cls z) := by
  let R := fun p => ∃ z x : Real M,
    p = M.ordered z.v x.v ∧ degree x = read M g (cls z)
  have dr : IU823FO.D (base M) R := by
    unfold R
    apply IU823FO.D.exR
    apply IU823FO.D.exR
    apply IU823FO.D.and
    · sets881
    exact (V.degree (RV.view (V.last _))).eq
      ((V.const g).rd (IU882.vCls (RV.view (V.last _).up)))
  obtain ⟨S,hS⟩ := sep (cross M (IU882.C M) (IU882.C M)) dr
  have typed : IU821FO.Typed M S := by
    intro p hp
    obtain ⟨z,x,e,_⟩ := ((hS _).mp hp).2
    exact ⟨z,x,e⟩
  have total : IU821FO.Total M S := by
    intro z
    obtain ⟨x,hx⟩ := (mem_degrees _).mp (hg.2 _ ((IU882.q_spec _).mpr ⟨z,rfl⟩))
    exact ⟨x,(hS _).mpr ⟨in_cross ((IU882.C_spec _).mpr ⟨z,rfl⟩)
      ((IU882.C_spec _).mpr ⟨x,rfl⟩),z,x,rfl,hx.symm⟩⟩
  obtain ⟨H,c,d,h,k,u⟩ := (IU821FO.printed_local_selection_821 M ad S typed total).2
  refine ⟨H,c,d,h,k,fun z hz => ?_⟩
  obtain ⟨a,b,e,v⟩ := ((hS _).mp (u z _ hz (eval_rel h z))).2
  obtain ⟨eq,eq'⟩ := op_inj (M:=M) e
  rw [← Real.ext eq,← Real.ext eq'] at v
  exact v

end IU891.RandomSection

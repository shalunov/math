import IU873Choose
/-! The relative GL₁ theorem on the internal reals of M. A dyadic tail
union replaces a countable Borel-Cantelli sum. The bound on the exceptional
indices and their table may depend on the individual tail. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU873.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6500000
set_option maxRecDepth 4800
variable {o : Fn M} {a b c d e f g : Fn M}
variable {Γ : Type u} {A : Ctx M Γ} {i j k t v w : Γ → N M} {x : Γ → Real M}


theorem eventual_success (ad : AD M) {z : Real M} {u : Fn M} (t : Inside u)
    (d : ∀ e, good z e (u e)) :
    IU881.Fair M (fun a => ∃ k, ∀ e, k ≤ e → ¬ miss z e (u e) a) := by
  apply (fair_iff _).mpr
  intro k
  let F := fun j => miss z (plus k j) (u (plus k j))
  have p : ChoiceDef M F := by
    intro Δ B i x n v
    let e := (Num.const k).add n
    let y := IU881.joinV (RV.const z) v
    exact (haltsD y e).and (byTimeD y e ((FnV.fixed t).call e).hi).neg
  have q : Thin (fun a => ∃ j, F j a) k :=
    thin_sum ad p fun j => by rw [ps];exact thin_miss (d _)
  apply q.sub
  intro a h
  apply byContradiction
  intro r
  refine h ⟨k,fun e l => ?_⟩
  obtain ⟨j,rfl⟩ := apart l
  exact fun v => r ⟨j,v⟩

theorem patch {z y : Real M} {k : N M} {P : N M → Prop}
    (d : Check (bit y) P) (h : ∀ e, k ≤ e → (bit z e = 1 ↔ P e)) :
    TLe z y := by
  obtain ⟨f,u,t⟩ := d
  let w := tab k (bit z)
  open Computes in
    apply (ident.iflt (kon k) ((kon w).look ident) (u.ifz (kon 1) (kon 0))).cong
  intro j
  split
  next l => exact look_tab (bitIn z) l
  next l =>
    have r := (t j).trans (h j ((total k j).resolve_right l)).symm
    by_cases b : f j = 0
    · rw [ite_eq_left b]; exact (r.mp b).symm
    rw [ite_eq_right b]
    exact (ite_eq_right (fun m => b (r.mpr (bit_one.mpr m)))).symm

theorem forward {z a : Real M} {u : Fn M} (t : Computes (bit (jump z)) u)
    (h : ∃ k, ∀ e, k ≤ e → ¬ miss z e (u e) a) :
    TLe (jump (join z a)) (join (jump z) a) := by
  obtain ⟨k,h⟩ := h
  let y := join (jump z) a
  have v : TLe (join z a) y :=
    join_le ((le_jump z).trans (join_l _ _)) (join_r _ _)
  have w := Computes.trans (join_l (jump z) a) t
  apply patch (k:=k) (P:=fun j => approx z j (hi (u j)) a)
    (query_time (r:=fun _ => join z a) (Computes.ap v Computes.ident.right)
      Computes.ident w.right)
  intro e p
  rw [jump_bit]
  exact ⟨fun r => byContradiction (fun b => h _ p ⟨r,b⟩),
    fun ⟨j,_,r⟩ => ⟨j,r⟩⟩

theorem reverse (z a : Real M) :
    TLe (join (jump z) a) (jump (join z a)) :=
  join_le (jump_mono (join_l _ _)) ((join_r _ _).trans (le_jump _))

theorem relative_generalized_low (ad : AD M) (z : Real M) :
    IU881.Fair M (fun a => degree (jump (join z a)) = degree (join (jump z) a)) := by
  obtain ⟨u,t,d⟩ := select_stage z
  exact fair_mono (eventual_success ad t.1 d) (fun _ h =>
    (degree_eq _ _).mpr ⟨forward t h,reverse _ _⟩)

end IU873.Machine

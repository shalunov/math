import IU873Tables
/-! The relative jump is the halting set of the finite-record machine.
Its search completeness and monotonicity use exactly the public TLe. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU873.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6500000
set_option maxRecDepth 4800
variable {o : Fn M} {a b c d e f g : Fn M}
variable {Γ : Type u} {A : Ctx M Γ} {i j k t v w : Γ → N M} {x : Γ → Real M}


def Halts (z : Real M) (e : N M) := ∃ w, Witness (bit z) e w

theorem witnessD (u : RV A x) (a : Num A i) (b : Num A j) :
    D A (fun t => Witness (bit (x t)) (i t) (j t)) := by
  unfold Witness Valid line unary binary recurrence recArg preArg findZero select tag avail
  dsimp only
  jl
  exact u.up.up

theorem haltsD (u : RV A x) (a : Num A i) : D A (fun t => Halts (x t) (i t)) :=
  D.exN (r:=fun t w => Witness (bit (x t)) (i t) w)
    (witnessD u.up a.up (Num.norm (V.last A)))

def jump (z : Real M) := view M (IU881.cut M M.omega fun t => Halts z (asN M t))

theorem jumpV (u : RV A x) : RV A (fun t => jump (x t)) :=
  RV.view (IU881.vcut (V.const _) (haltsD u.up (Num.norm (V.last A))))

theorem jump_bit (z : Real M) (e : N M) : bit (jump z) e = 1 ↔ Halts z e := by
  let s := IU881.cut M M.omega fun t => Halts z (asN M t)
  have r (j) : M.mem j s ↔ M.mem j M.omega ∧ Halts z (asN M j) :=
    IU881.mem_cut _ (haltsD (RV.const _) (Num.norm (V.root M))) _
  let a : Real M := ⟨s,fun j t => ((r j).mp t).1⟩
  rw [bit_one,show jump z = a from view_eq a]
  change M.mem e.v s ↔ _
  rw [r,asN_v,and_iff_right e.ok]

theorem execution_code (h : Inside o) (t : Computes o f) :
    ∃ (p k : N M) (F : M.obj), k < lo p ∧ Executes o p F (lo p) ∧ cell M F k = f := by
  obtain ⟨_,n,k,P,F,_,l,_,c,e⟩ := (IU823FO.Machine.program_iff h).mp t
  refine ⟨tab n (val M P),k,F,?_,?_,e.symm⟩
  · rwa [lo_tab]
  · rw [lo_tab]
    intro i u
    rw [look_tab (fnVal M P) u]
    exact (c i u).2

theorem search_index (z : Real M) (t : Computes (bit z) f) :
    ∃ code, ∀ i, Halts z (cp code i) ↔ ∃ j, f (cp i j) = 0 := by
  obtain ⟨p,k,F,l,c,rfl⟩ := execution_code (bitIn z) t
  refine ⟨cp p k,fun i => ⟨?_,?_⟩⟩
  · rintro ⟨w,h⟩
    simp only [Witness,lo_cp,hi_cp] at h
    obtain ⟨_,v,u,e⟩ := h
    exact ⟨hi (cp i (lo w)),by rw [hi_cp,← sound c v k l _ u];exact e⟩
  rintro ⟨j,e⟩
  obtain ⟨r,d,v⟩ := complete (bitIn z) c (S (cp i j))
  have a := Sle.mp (d k l).1
  refine ⟨cp j r,?_⟩
  simp only [Witness,lo_cp,hi_cp]
  exact ⟨l,v r (fun _ _ => rfl),a,((d k l).2 _ a).trans e⟩

theorem jump_test {z : Real M} {R : N M → N M → Prop}
    (t : Check (bit z) (fun i => R (lo i) (hi i))) :
    ∃ code, ∀ i, bit (jump z) (cp code i) = 1 ↔ ∃ j, R i j := by
  obtain ⟨_,f,r⟩ := t
  obtain ⟨c,q⟩ := search_index z f
  exact ⟨c,fun i => (jump_bit _ _).trans ((q i).trans
    (exists_congr fun j => by simpa only [lo_cp,hi_cp] using r (cp i j)))⟩

theorem reduce_test {x z : Real M} {R : N M → N M → Prop}
    (t : Check (bit z) (fun i => R (lo i) (hi i)))
    (e : ∀ i, bit x i = 1 ↔ ∃ j, R i j) : TLe x (jump z) := by
  obtain ⟨c,h⟩ := jump_test (R:=R) t
  have eq : x = tape (fun i => bit (jump z) (cp c i)) := by
    have g := (Computes.self (bitIn (jump z))).ap ((Computes.kon c).pair Computes.ident)
    apply Real.by_mem
    intro i
    rw [← bit_one,← bit_one,g.1.bit_tape,bit_bool,h,e]
  rw [eq]
  have g := (Computes.self (bitIn (jump z))).ap ((Computes.kon c).pair Computes.ident)
  exact g.cong fun i => by rw [g.1.bit_tape,bit_bool]

theorem le_jump (z : Real M) : TLe z (jump z) := by
  apply reduce_test (R:=fun i _ => bit z i = 1)
    (Check.eq ((Computes.self (bitIn z)).ap Computes.ident.left) (Computes.kon _))
  exact fun _ => ⟨fun h => ⟨0,h⟩,fun ⟨_,h⟩ => h⟩

theorem jump_mono {x y : Real M} (t : TLe x y) : TLe (jump x) (jump y) := by
  obtain ⟨a,d,e⟩ := check_witness (bitIn x) Computes.ident.left Computes.ident.right
  exact reduce_test (R:=Witness (bit x)) ⟨a,Computes.trans t d,e⟩ (jump_bit _)

theorem jump_degree {x y : Real M} (e : degree x = degree y) :
    degree (jump x) = degree (jump y) := by
  obtain ⟨a,b⟩ := (degree_eq _ _).mp e
  exact (degree_eq _ _).mpr ⟨jump_mono a,jump_mono b⟩

end IU873.Machine

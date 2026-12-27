import IU881TicketBound
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}
open IU821FO (pow pow_pos stretch stretchD stretch_zero stretch_s)
local infixl:70 " *ₘ " => IU862.Native.Arithmetic.times
local infixl:65 " +ₘ " => plus
open IU821FO (Level extend InCyl Cyl cyl_eq own)
variable {β r s : Nat} {u v : N M}
open IU821FO (cylD)
open IU821FO (agreeCyl unword unword_cyl)
variable {objs : N M → M.obj} {meas : M.obj → M.obj}
variable {Φ : N M → Real M → M.obj}
variable {s₁ s₂ s₃ s₄ δ ε : SR M} {Ψ : N M → Real M → M.obj}
variable {J K L₁ L₂ : N M → SR M}
variable {r₁ r₂ : SR M}
variable {Z₁ Z₂ : N M → Real M → M.obj}
variable {R₁ : N M → N M → Real M → M.obj}
variable {ρ : Real M → N M}
def lookupSlot (n : N M) (x : Real M) := cp (tagOf d x) (Cyl (observes d x) n)
def requestAt (ρ : Real M → N M) (B : M.obj) (n j v : N M) :=
  ∃ x : Real M, ¬ M.mem x.v B ∧ lookupSlot d n x = j ∧ ρ x = v

theorem lookupSlotV (n : N M) (h : RV A y) :
    Num A (fun t => lookupSlot d n (y t)) :=
  (tagOfV d h).cp (cylD (observationV _ _ h) (Num.const n))

theorem requestAtV (r : codedTicket M ρ) (B : M.obj) (n : N M) (h : Num A i) (e : Num A j) :
    D A (fun t => requestAt d ρ B n (i t) (j t)) := by
  apply D.exR
  have x := RV.view (V.last A)
  exact (x.v.mem (V.const B)).neg.and
    (((lookupSlotV d n x).eq h.up).and ((r x).eq e.up))

theorem finite_table (ad : AD M) (h : revealedSystem d) (r : codedTicket M ρ) (k : N M) :
    ∃ B, tiny M d.μ B k ∧ ∃ n T, ∀ x, ¬ M.mem x.v B →
      soundInput d x ∧ look T (lookupSlot d n x) = ρ x := by
  have t : codedTicket M (fun x => cp (tagOf d x) (ρ x)) :=
    fun w => (tagOfV d w).cp (r w)
  obtain ⟨B,b,n,l,u,e⟩ := ticket_bound d (ρ:=fun x => cp (tagOf d x) (ρ x)) ad h t k
  obtain ⟨m,g⟩ := (IU821FO.level_count (M:=M) n).bounded
  let f := fun j => pick 0 (requestAt d ρ B n j)
  have w : Inside f := graph_exists (Num.pick (r:=fun a => requestAt d ρ B n (asN M a))
    (requestAtV d r _ _ (Num.norm (V.root M)).up (Num.norm (V.last _))))
  refine ⟨B,b,n,tab (S (cp l m)) f,fun x p => ⟨(u x p).1,?_⟩⟩
  have a : tagOf d x ≤ l := ll (cpL _ _) (le_of_lt (u x p).2)
  have y : Cyl (observes d x) n ≤ m := le_of_lt (g _ ⟨_,rfl⟩)
  have q : lookupSlot d n x < S (cp l m) := ltS.mpr
    (ll (monoL _ (monoT (ll (monoL _ a) (monoR _ y)))) (monoR _ y))
  have c : requestAt d ρ B n (lookupSlot d n x) (ρ x) := ⟨x,p,rfl,rfl⟩
  apply (look_tab w q).trans
  apply pick_spec c
  rintro _ ⟨z,v,j,rfl⟩
  obtain ⟨j₁,j₂⟩ := cp_inj j
  exact (cp_inj (e z x v p ⟨(u z v).1.2,(u x p).1.2,j₁,j₂⟩)).2

theorem slot_computable (n T t : N M) (x : Real M) :
    Computes (bit x) (fun _ => look T (cp t (Cyl x n))) := by
  have f := Computes.self (bitIn x)
  exact (Computes.kon T).look ((Computes.kon t).pair ((Computes.kon n).tab
    (r:=fun _ => bit x) (f.ap Computes.ident.right)))
end IU881.Freeze.Block.Fourier

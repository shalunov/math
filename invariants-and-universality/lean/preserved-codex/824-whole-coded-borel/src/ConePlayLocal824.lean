import ConePlayStamp824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3900000
set_option maxRecDepth 5500
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed IU824Pick
noncomputable section
namespace Brief824.Degree.ConeMachine
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {a : Γ → Real M} {i j : Γ → N M}
variable {B : Real M → Real M}
variable (d : ∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M}, RV A x → RV A (fun t => B (x t)))
variable (l : ∀ i : N M, ∃ n, Local n (fun a => bit (B a) i = 1))

def modulus (B : Real M → Real M) (i : N M) :=
  minim (fun n => Local n (fun a => bit (B a) i = 1))

include d
theorem localD (u : Num A i) (v : Num A j) :
    D A (fun t => Local (j t) (fun a => bit (B a) (i t) = 1)) := by
  apply D.allR
  apply D.allR
  let x := (RV.view (V.last A)).up
  let y := RV.view (V.last A.up)
  exact (agreeD x y v.up.up).imp
    (((bitD (d x) u.up.up).eq (Num.const 1)).imp ((bitD (d y) u.up.up).eq (Num.const 1)))

theorem modulusD (u : Num A i) : Num A (fun t => modulus B (i t)) :=
  minD (P:=fun t n => Local n (fun a => bit (B a) (i t) = 1))
    (localD d u.up (Num.norm (V.last A)))

include l in
theorem modulus_local (i : N M) : Local (modulus B i) (fun a => bit (B a) i = 1) :=
  (min_spec (P:=fun n => Local n (fun a => bit (B a) i = 1))
    (fun u => localD d (Num.const i) u) (l i)).1

theorem lookup_set (out : Bool) :
    ∃ y : Real M, ∀ i : N M,
      (M.mem i.v y.v ↔ ∃ x : Real M, ∃ n, i = stamp x n (modulus B n) ∧
        (out = true → bit (B x) n = 1)) := by
  let P := fun i : N M => ∃ x : Real M, ∃ n, i = stamp x n (modulus B n) ∧
        (out = true → bit (B x) n = 1)
  have e : D (base M) (fun z => P (asN M z)) := by
    apply D.exR
    apply D.exN
    let r := (RV.view (V.last (base M))).up
    let n := Num.norm (V.last (base M).up)
    apply D.and ((Num.norm (V.root M)).up.up.eq (stampD r n (modulusD d n)))
    have t := (bitD (d r) n).eq (Num.const 1)
    cases out
    · exact (t.imp t).congr (fun _ => by simp)
    · exact t.congr (fun _ => by simp)
  obtain ⟨Y,v⟩ := sep M.omega e
  exact ⟨⟨Y,fun z t => ((v z).mp t).1⟩,fun i =>
    (v i.v).trans (by rw [asN_v,and_iff_right i.ok])⟩

include l in
theorem lookup_tables :
    ∃ y z : Real M, ∀ (x : Real M) (n : N M),
      (∀ i, bit y (stamp x n i) = 1 ↔ i = modulus B n) ∧
      bit z (stamp x n (modulus B n)) = bit (B x) n := by
  obtain ⟨y,s⟩ := lookup_set d false
  obtain ⟨z,t⟩ := lookup_set d true
  refine ⟨y,z,fun x n => ⟨?_,?_⟩⟩
  · intro i
    have f : M.mem (stamp x n i).v y.v ↔ i = modulus B n := by
      rw [s]
      refine ⟨?_,fun eq => ⟨x,n,by rw [eq],fun k => False.elim (Bool.false_ne_true k)⟩⟩
      rintro ⟨a,m,b,_⟩
      obtain ⟨rfl,u,_⟩ := stamp_inj _ _ _ _ _ _ b
      exact u
    unfold bit
    rw [f]
    split <;> simp [Ne.symm nz] <;> assumption
  have g : M.mem (stamp x n (modulus B n)).v z.v ↔ bit (B x) n = 1 := by
    rw [t]
    refine ⟨?_,fun u => ⟨x,n,rfl,fun _ => u⟩⟩
    rintro ⟨a,m,b,g⟩
    obtain ⟨rfl,_,e⟩ := stamp_inj _ _ _ _ _ _ b
    exact modulus_local d l n a x (fun i k => (e i k).symm) (g rfl)
  unfold bit at g ⊢
  rw [g]
  split <;> simp [Ne.symm nz,nz] <;> assumption
end Brief824.Degree.ConeMachine

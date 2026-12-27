import IU883PrefixGraphs
open IU16410 IU823FO IU882 Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU883.Causal
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {a b : Γ → Real M}
variable {x y u v z : Real M} {n m L : N M}

theorem raw_act {F : M.obj} (h : Maps M (C M) (C M) F) (x : Real M) :
    (actOn F x).v = read M F x.v := by
  obtain ⟨z,e⟩ := (C_spec _).mp (h.2 _ (real_mem x))
  rw [actOn,e,view_eq]

theorem close_d (p : RV A a) (q : RV A b) (t : Num A i) :
    D A (fun s => Close (a s) (b s) (i s)) := by
  apply D.allN
  have z := Num.norm (V.last A)
  exact (z.lt t.up).imp ((p.up.bit.call z).eq (q.up.bit.call z))

def ModAt (F : M.obj) (x : Real M) (n : N M) :=
  ∃ k, ∀ y, Close x y k → Close (actOn F x) (actOn F y) n

theorem mod_d (F : M.obj) (x : Real M) (p : Num A i) :
    D A (fun s => ModAt F x (i s)) := by
  apply D.exN
  apply D.allR
  have y := RV.view (V.last A.up)
  exact (close_d (RV.const x) y (Num.norm (V.last A)).up).imp
    (close_d (RV.const _) (act_v F y) p.up.up)

theorem cyl_transfer {w : N M} (a : Cylinder w x) (b : Close x y (lo w)) :
    Cylinder w y := fun i h => (b i h).symm.trans (a i h)

theorem close_self {j : N M} (a : Cylinder (headWord x j) y) : Close x y j := by
  intro i l
  have t := a i (by rwa [prefix_len])
  rwa [prefix_read _ l,bit_bool,eq_comm] at t

theorem local_mod {F : M.obj} {c : Real M} (h : Coded M F c) (x : Real M) (n : N M) :
    ModAt F x n := by
  apply D.ind (r:=ModAt F x) (mod_d F x (Num.norm (V.root M))) _ _ n
  · exact ⟨0,fun _ _ i l => (lt0 i l).elim⟩
  · rintro j ⟨k,a⟩
    obtain ⟨w,b,t⟩ := h.2.2 x j
    refine ⟨plus k (lo w),fun y e i l => ?_⟩
    rcases ltS.mp l with f|f
    · rw [f]
      have r := t y (cyl_transfer b fun i g => e i (tll g (leQ _ _)))
      rw [← raw_act h.1 x,← raw_act h.1 y,bit_test,bit_test] at r
      rcases binary (actOn F x) j with o|o <;> rcases binary (actOn F y) j with s|s <;>
        simp [o,s,Ne.symm nz] at r ⊢
    · exact a y (fun i g => e i (tll g (leP _ _))) i f

/-- Both graphs are evaluated with the original model's read operation. -/
def Composite (M : Model.{u}) (F G H : M.obj) (c : Real M) :=
  Coded M H c ∧ ∀ x : Real M, read M H x.v = read M G (read M F x.v)

theorem compose_coded {F G : M.obj} {b c : Real M} (p : Coded M F b) (q : Coded M G c) :
    ∃ H r, Composite M F G H r := by
  obtain ⟨H,h,e⟩ := IU882.compose p.1 q.1
  have r (x : Real M) := e _ (real_mem x)
  have l : Local M H := by
    intro x i
    obtain ⟨w,a,t⟩ := q.2.2 (actOn F x) i
    obtain ⟨n,g⟩ := local_mod p x (lo w)
    refine ⟨headWord x n,cylinder_self _ _,fun y s => ?_⟩
    have o := t _ (cyl_transfer a (g y (close_self s)))
    rw [raw_act p.1,raw_act p.1] at o
    rwa [r,r]
  obtain ⟨u,k⟩ := real_code h l
  exact ⟨H,u,k,r⟩

end IU883.Causal

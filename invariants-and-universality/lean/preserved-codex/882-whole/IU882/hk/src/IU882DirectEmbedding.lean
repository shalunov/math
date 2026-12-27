import IU882Blocks
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Direct
universe u
variable {M : Model.{u}}
open Machine
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {Γ : Type u} {A : Ctx M Γ} {a b : Γ → Real M} {i j k : Γ → N M}

theorem one_bit {x y : Real M} {i}
    (h : bit x (slot i) = bit y (slot i)) : bit (encode x) i = bit (encode y) i := by
  rw [encode_bit,encode_bit,select,select,h]

theorem preserves {x y : Real M} (h : E0 x y) :
    degree (encode x) = degree (encode y) := by
  obtain ⟨i,t⟩ := h
  have k : E0 (encode x) (encode y) :=
    ⟨pos i,fun j l => one_bit (t _ (slot_low l))⟩
  exact (degree_eq _ _).mpr ⟨k.le,k.symm.le⟩

theorem directs {x y : Real M} {e i : N M}
    (c : ComputesAt (encode x) (encode y) e) (l : e ≤ i) (a : bit x i = 0) :
    bit y i = 0 := by
  apply byContradiction
  intro b
  have hx := slice_select x i
  have hy := slice_select y i
  rw [select,ite_eq_left a] at hx
  rw [select,ite_eq_right b] at hy
  exact (block_ok i (pos i)).2.2 _ _ hx hy e l c

theorem reflects {x y : Real M} (h : degree (encode x) = degree (encode y)) : E0 x y := by
  obtain ⟨u,v⟩ := (degree_eq _ _).mp h
  obtain ⟨e,c⟩ := continuous_cover v
  obtain ⟨f,d⟩ := continuous_cover u
  refine ⟨plus e f,fun i l => ?_⟩
  have g : bit x i = 0 ↔ bit y i = 0 :=
    ⟨directs c (ll (leP _ _) l),directs d (ll (leQ _ _) l)⟩
  calc
    bit x i = bool (bit x i) := (bit_bool _ _).symm
    _ = bool (bit y i) := by unfold IU823FO.bool; simp only [g]
    _ = bit y i := bit_bool _ _

theorem code_graph (M : Model.{u}) :
    ∃ g, Maps M (C M) (C M) g ∧
      ∀ x : Real M, read M g x.v = (encode x).v := by
  obtain ⟨g,h,e⟩ := realize (C M) (C M)
    (fun z => (encode (view M z)).v)
    (dEncode (RV.view (V.root M))).v (fun _ _ => (C_spec _).mpr ⟨_,rfl⟩)
  exact ⟨g,h,fun x => by rw [e _ ((C_spec _).mpr ⟨x,rfl⟩),view_eq]⟩

theorem local_graph {g : M.obj} (e : ∀ x : Real M, read M g x.v = (encode x).v) : Local M g := by
  intro x i
  let w := tab (S (slot i)) (bit x)
  have h : Cylinder w x := by
    intro j hj
    rw [show lo w = S (slot i) from lo_tab _ _] at hj
    rw [show look w j = bit x j from look_tab (bitIn x) hj,bit_bool]
  refine ⟨w,h,fun y k => ?_⟩
  have l : slot i < lo w := by rw [show lo w = S (slot i) from lo_tab _ _]; exact next _
  have b := one_bit ((h _ l).trans (k _ l).symm)
  rw [e,e]
  unfold bit at b
  by_cases a : M.mem i.v (encode x).v <;> by_cases c : M.mem i.v (encode y).v <;>
    simp [a,c,nz,Ne.symm nz] at b ⊢

theorem direct_embedding (M : Model.{u}) : Embedding M := by
  obtain ⟨g,h,e⟩ := code_graph M
  refine ⟨g,h,local_graph e,fun x y => ?_⟩
  rw [e,e,view_eq,view_eq]
  exact ⟨preserves,reflects⟩

/-- The graph, code, descended injection and total inverse are all
members of the original model. No appeal to an external inner model. -/
theorem coded_carrier (M : Model.{u}) :
    ∃ (g : M.obj) (c : Real M) (j r : M.obj),
      Coded M g c ∧ Reduces M g ∧ Maps M (Q M) (Deg M) j ∧ inj M (Q M) j ∧
      (∀ z : Real M, read M j (cls z) = degree (view M (read M g z.v))) ∧
      Maps M (Deg M) (Q M) r ∧
      (∀ q, M.mem q (Q M) → read M r (read M j q) = q) ∧
      (∀ d, M.mem d (Deg M) → (¬ ∃ q, M.mem q (Q M) ∧ read M j q = d) →
        read M r d = cls (blank M)) := by
  obtain ⟨g,m,l,e⟩ := direct_embedding M
  obtain ⟨c,h⟩ := real_code m l
  obtain ⟨j,v,w,t⟩ := induce_injection e
  obtain ⟨r,u,a,b⟩ := extend_inverse v w ((q_spec _).mpr ⟨blank M,rfl⟩)
  exact ⟨g,c,j,r,h,e,v,w,t,u,a,b⟩
end IU882.Direct

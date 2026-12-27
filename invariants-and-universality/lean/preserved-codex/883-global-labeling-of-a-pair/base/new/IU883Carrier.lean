import IU883Compact
open IU16410 IU823FO IU622F IU882 Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU883
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

def actOn (G : M.obj) (x : Real M) := view M (read M G x.v)
theorem act_v (G : M.obj) {x : Γ → Real M} (e : RV A x) :
    RV A (fun t => actOn G (x t)) := RV.view ((V.const G).rd e.v)

theorem real_mem (x : Real M) : M.mem x.v (C M) := (C_spec _).mpr ⟨_,rfl⟩

theorem bit_test (x : Real M) (i : N M) : M.mem i.v x.v ↔ bit x i = 1 := by
  unfold bit
  by_cases h : M.mem i.v x.v <;> simp [h,Ne.symm nz]

theorem cylinder_self (x : Real M) (n : N M) : Cylinder (headWord x n) x := by
  intro i h
  rw [prefix_len] at h
  rw [prefix_read _ h,bit_bool]

/-- A graph and its code are obtained by replacement and separation, with
the bit modulus permitted to be a different internal number for every bit. -/
theorem make_map (F : Real M → Real M)
    (v : RV (base M) (fun z => F (view M z)))
    (dep : ∀ i : N M, ∃ j : N M, ∀ x y, bit x j = bit y j → bit (F x) i = bit (F y) i) :
    ∃ (G : M.obj) (c : Real M), Coded M G c ∧ ∀ x : Real M, read M G x.v = (F x).v := by
  obtain ⟨G,m,e⟩ := realize (C M) (C M) _ v.v (fun _ _ => real_mem _)
  have eq (x : Real M) : read M G x.v = (F x).v := by
    rw [e _ (real_mem _),view_eq]
  have l : Local M G := by
    intro x i
    obtain ⟨j,d⟩ := dep i
    refine ⟨headWord x (S j),cylinder_self _ _,fun y h => ?_⟩
    have b := h j (by rw [prefix_len]; exact next _)
    rw [prefix_read _ (next _),bit_bool] at b
    rw [eq,eq,bit_test,bit_test,d x y b.symm]
  obtain ⟨c,k⟩ := real_code m l
  exact ⟨G,c,k,eq⟩

theorem image_closed {a : Real M} (d : DenseAt 1 a) {R : M.obj}
    (e : ∀ z, M.mem z R ↔ ∃ x : Real M, z = (embed a x).v) : ClosedRange M R := by
  intro z h
  apply (e _).mpr
  refine ⟨decode a z,congrArg Real.v (Real.by_bit ?_)⟩
  intro i
  have b := (bracket d i).1
  obtain ⟨y,r,t⟩ := h (S i)
  obtain ⟨x,q⟩ := (e _).mp r
  obtain rfl : y = embed a x := Real.ext q
  have f := t _ (ltS.mpr b)
  rw [marker d] at f
  rw [t i (next _),read_embed,read_embed,read_decode,f]

def Carrier (M : Model.{u}) (G L R : M.obj) (u v : Real M) :=
  Coded M G u ∧ Coded M L v ∧ inj M (C M) G ∧ Reduces M G ∧
  (∀ x : Real M, read M L (read M G x.v) = x.v) ∧
  (∀ z, M.mem z R ↔ ∃ x : Real M, z = read M G x.v) ∧
  ClosedRange M R ∧ CompactRange M R ∧
  (∀ x y : Real M, E0 x y → E0 (actOn G x) (actOn G y)) ∧
  (∀ x y : Real M, ¬ E0 x y → ¬ TLe (actOn G y) (actOn G x))

/-- One compact coded embedding and its global continuous decoder.
No perfect set, selector or continuous reduction is an input. -/
theorem compact_carrier (M : Model.{u}) (ad : AD M) :
    ∃ G L R u v, Carrier M G L R u v := by
  obtain ⟨a,d,k⟩ := avoid ad
  obtain ⟨G,u,m,e⟩ := make_map (embed a) (embed_v _ (RV.view (V.root _))) (by
    intro i
    refine ⟨stage a i,fun x y h => ?_⟩
    rw [read_embed,read_embed,h])
  obtain ⟨L,v,o,r⟩ := make_map (decode a) (decode_v _ (RV.view (V.root _))) (by
    intro i
    refine ⟨pos a i,fun x y h => ?_⟩
    rw [read_decode,read_decode,h])
  obtain ⟨R,j⟩ := real_range (fun x => (embed a x).v) (embed_v a (RV.view (V.root M))).v
  have c := image_closed d j
  have left (x : Real M) : read M L (read M G x.v) = x.v := by rw [e,r,left_inv d]
  have eq (x : Real M) : actOn G x = embed a x := by unfold actOn; rw [e,view_eq]
  refine ⟨G,L,R,u,v,m,o,?_,?_,left,?_,c,closed_compact c,?_,?_⟩
  · intro s t hs ht h
    obtain ⟨x,rfl⟩ := (C_spec _).mp hs
    obtain ⟨y,rfl⟩ := (C_spec _).mp ht
    exact (left x).symm.trans ((congrArg (read M L) h).trans (left y))
  · intro x y
    rw [e,e,view_eq,view_eq]; exact reduces d k x y
  · intro z; simp only [e,j]
  · intro x y h; rw [eq,eq]; exact tail d h
  · intro x y h; rw [eq,eq]; exact k _ _ (full_hit d h (E0.refl _) (E0.refl _))

end IU883

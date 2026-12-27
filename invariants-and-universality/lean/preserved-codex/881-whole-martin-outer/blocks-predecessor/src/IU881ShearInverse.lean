import IU881ShearTape
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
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

variable {t : N M}

structure Lines (l w a b : N M) : Prop where
  pos : 0 < w
  dst : slot l w a
  src : slot l w b
  diff : a ≠ b

theorem carry_bit (a b w t k : N M) (x : Real M) :
    carry a b w t x k = 0 ∨ carry a b w t x k = 1 := by
  apply D.ind (r:=fun i => carry a b w t x i = 0 ∨ carry a b w t x i = 1)
    _ (.inl (carry_zero _ _ _ _ _)) _ k
  · have g := carryV a b w t (RV.const x) (Num.norm (V.root M))
    exact (g.eq (Num.const _)).or (g.eq (Num.const _))
  intro i _
  rw [carry_succ,nextCarry]
  split
  · exact two_bits _ _
  split <;> simp

theorem shear_src (f : Lines l w a b) (t i : N M) (x : Real M) :
    bit (shear a b w t x) (lineSlot b w i) = bit x (lineSlot b w i) :=
  shear_fixed a b t _ f.pos x (slot_neq f.src f.dst f.pos (Ne.symm f.diff) i)

theorem reverse_step {r s u : N M} (v : t = 0 ∨ t = 1) (p : r = 0 ∨ r = 1)
    (q : s = 0 ∨ s = 1) (h : u = 0 ∨ u = 1) :
    nextCarry (toggleBit t) (bx r (bx s u)) s u = nextCarry t r s u := by
  rcases v with rfl|rfl <;> rcases p with rfl|rfl <;> rcases q with rfl|rfl <;>
    rcases h with rfl|rfl <;> simp [bx,toggleBit,nextCarry,nz]

theorem carry_reverse (f : Lines l w a b) (v : t = 0 ∨ t = 1) (x : Real M) (i : N M) :
    carry a b w (toggleBit t) (shear a b w t x) i = carry a b w t x i := by
  apply D.ind (r:=fun k => carry a b w (toggleBit t) (shear a b w t x) k = carry a b w t x k) _ _ _ i
  · have j := Num.norm (V.root M)
    exact (carryV _ _ _ _ (RV.const _) j).eq (carryV _ _ _ _ (RV.const _) j)
  · rw [carry_zero,carry_zero]
  intro k h
  rw [carry_succ,carry_succ,h,shear_dst _ _ _ _ f.pos,shear_src f]
  exact reverse_step v (two_bits _ _) (two_bits _ _) (carry_bit _ _ _ _ _ _)

theorem shear_inverse (f : Lines l w a b) (v : t = 0 ∨ t = 1) (x : Real M) :
    shear a b w (toggleBit t) (shear a b w t x) = x := by
  apply Real.by_bit
  intro i
  by_cases h : ∃ k, i = lineSlot a w k
  · obtain ⟨k,rfl⟩ := h
    rw [shear_dst _ _ _ _ f.pos,carry_reverse f v,shear_src f,shear_dst _ _ _ _ f.pos,bxlaw,bit_bool]
  have u := not_exists.mp h
  rw [shear_fixed _ _ _ _ f.pos _ u,shear_fixed _ _ _ _ f.pos _ u]

theorem shear_degree (f : Lines l w a b) (v : t = 0 ∨ t = 1) (x p : Real M) :
    degree (join p x) = degree (join p (shear a b w t x)) := by
  have u := shear_computable a b (toggleBit t) f.pos (shear a b w t x)
  rw [shear_inverse f v] at u
  rw [← IU862.Native.join_degree_spec,← IU862.Native.join_degree_spec,
    (degree_eq _ _).mpr ⟨u,shear_computable a b t f.pos x⟩]

theorem carry_congr (f : Lines l w a b) (t : N M)
    (u : TapePrefix M (lineSlot l w k) x z) : carry a b w t x k = carry a b w t z k := by
  revert u
  apply D.ind (r:=fun i => TapePrefix M (lineSlot l w i) x z →
      carry a b w t x i = carry a b w t z i) _ _ _ k
  · have j := Num.norm (V.root M)
    apply D.imp _ ((carryV _ _ _ _ (RV.const _) j).eq (carryV _ _ _ _ (RV.const _) j))
    apply D.allN
    have y := Num.norm (V.last (base M))
    exact (y.lt (lineSlotV l w j.up)).imp (((RV.const x).bit.call y).eq ((RV.const z).bit.call y))
  · intro _
    rw [carry_zero,carry_zero]
  intro i h g
  rw [carry_succ,carry_succ,h (fun j t => g j (trans t (line_strict l f.pos (next _)))),
    g _ (slot_high f.dst i),g _ (slot_high f.src i)]

theorem shear_prefix (f : Lines l w a b) (t : N M) (u : TapePrefix M (lineSlot l w k) x z) :
    TapePrefix M (lineSlot l w k) (shear a b w t x) (shear a b w t z) := by
  intro i v
  by_cases h : ∃ j, i = lineSlot a w j
  · obtain ⟨j,rfl⟩ := h
    have r := (slot_lt f.dst f.pos j k).mp v
    rw [shear_dst _ _ _ _ f.pos,shear_dst _ _ _ _ f.pos,u _ v,u _ (slot_before f.src f.pos r),
      carry_congr f t (fun j t => u j (trans t (line_strict l f.pos r)))]
  have e := not_exists.mp h
  rw [shear_fixed _ _ _ _ f.pos _ e,shear_fixed _ _ _ _ f.pos _ e,u _ v]

end IU881.Freeze.Block

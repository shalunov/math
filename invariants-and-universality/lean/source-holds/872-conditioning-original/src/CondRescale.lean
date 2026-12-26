import CondCoherent

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 12000000
noncomputable section
local infixl:65 " ⊞ " => h.stakeAdd
local infix:50 " ≼ " => stakeLe
local infix:50 " ≺ " => stakeLt
local notation "Z" => h.bz
local notation "S" => h.bs
variable {a b c d e f g i j k l n m z p q r s t u v w x y : BN M}
local infixl:70 " ⊠ " => h.vmul
local instance : Std.Associative h.stakeAdd := ⟨h.st_assoc⟩
local instance : Std.Commutative h.stakeAdd := ⟨h.st_comm⟩
local instance : Std.Associative h.vmul := ⟨h.vm_assoc⟩
local instance : Std.Commutative h.vmul := ⟨h.vm_comm⟩
local instance : Trans (stakeLe (M:=M)) (stakeLe (M:=M)) (stakeLe (M:=M)) := ⟨st_trans⟩
variable {A B C D F G H I K L O Q R X Y U W J T P E' Z' : V}
include h


variable {i' j' m' n' x' y' z' u' v' : V}

theorem cc_trim_bound (tr : CTrim M h.cthree.val a.val b.val e.val) :
    a ≼ b ⊞ (h.cthree ⊞ e) ∧ b ≼ a ⊞ (h.cthree ⊞ e) := by
  obtain ⟨w,hw,g,p⟩ := tr
  let v : BN M := ⟨w,hw⟩
  have le : v ≼ h.cthree ⊞ e := by
    rcases p with j|j
    · exact st_trans (show v ≼ h.cthree from j.1) (h.st_grow _ _)
    rw [show v = h.cthree ⊞ e from Subtype.ext (h.st_val _ _ j)]
    exact fun _ z => z
  rcases g with u|u
  · rw [show b = a ⊞ v from Subtype.ext (h.st_val a v u)]
    exact ⟨st_trans (h.st_grow _ _) (h.st_grow _ _),(h.st_left _).mpr le⟩
  rw [show a = b ⊞ v from Subtype.ext (h.st_val b v u)]
  exact ⟨(h.st_left _).mpr le,st_trans (h.st_grow _ _) (h.st_grow _ _)⟩

theorem cc_three (q2 : S (S Z) ≼ q) :
    h.cthree ⊞ q ≼ h.cthree ⊠ q := by
  have sq : S Z ≼ q := st_trans (h.st_le (h.st_lts.mpr (fun _ v => v))) q2
  have le : h.cthree ≼ q ⊞ q := by
    have e := h.st_add_le q2 sq
    rw [h.st_succ,h.st_zero] at e
    exact e
  unfold cthree
  rw [h.vm_ss,h.vm_ss,h.vm_ss,h.vm_zz,h.st_zadd]
  exact (h.st_mono _).mpr le

theorem cc_down (lo : CTrim M h.cthree.val a.val b.val e.val)
    (hi : CTrim M h.cthree.val c.val d.val f.val)
    (ca : c ≼ a ⊠ q ∧ a ⊠ q ≼ c ⊞ q) (db : d ≼ b ⊠ q ∧ b ⊠ q ≼ d ⊞ q)
    (pq : S (S Z) ≼ q) : e ⊠ e ⊠ (q ⊠ q) ≼ f ⊠ f := by
  obtain ⟨cd,dc⟩ := h.cc_trim_bound hi
  have one {a b c d : BN M} (ca : c ≼ a ⊠ q) (db : b ⊠ q ≼ d ⊞ q)
      (dc : d ≼ c ⊞ (h.cthree ⊞ f)) (ab : a ⊞ (h.cthree ⊞ e) = b) : e ⊠ q ≼ f := by
    have l := st_trans db ((h.st_mono q).mpr (st_trans dc ((h.st_mono _).mpr ca)))
    rw [← ab,h.vm_sum,h.vm_sum,h.st_assoc (a ⊠ q) (h.cthree ⊞ f) q] at l
    have m := (h.st_left _).mp l
    rw [h.st_assoc,h.st_comm f q,← h.st_assoc] at m
    exact (h.st_left _).mp (st_trans m ((h.st_mono f).mpr (h.cc_three pq)))
  have le : e ⊠ q ≼ f := by
    obtain ⟨w,hw,r,s⟩ := lo
    rcases s with y|y
    · rw [show e = Z from Subtype.ext y.2,h.vm_zz]
      exact h.st_zle _
    rw [h.st_val h.cthree e y] at r
    rcases r with x|x
    · exact one ca.1 db.2 dc (Subtype.ext (h.st_val _ _ x).symm)
    exact one db.1 ca.2 cd (Subtype.ext (h.st_val _ _ x).symm)
  rw [show e ⊠ e ⊠ (q ⊠ q) = e ⊠ q ⊠ (e ⊠ q) by ac_rfl]
  refine st_trans (h.vm_mono _ le) ?_
  rw [h.vm_comm f]
  exact h.vm_mono _ le

theorem cc_sum_graph_at (R D x : V) (m t : BN M) :
    ∃ H, ∀ j b : BN M, M.App H j.val b.val ↔
      ∃ G, h.CLog R D x m.val t.val j.val G ∧ M.App G j.val b.val := by
  obtain ⟨H,_,e⟩ := h.graph M.N M.N (fun j b =>
    ∃ G, h.CLog R D x m.val t.val j G ∧ M.App G j b)
    (by unfold CLog CTrim Sub IsFun MulTrace AddTrace;zf_form)
  exact ⟨H,fun j b => (e _ _).trans
    ⟨fun v => v.2.2,fun v => ⟨j.property,b.property,v⟩⟩⟩

end
end IU872.ZF.Ops.Model

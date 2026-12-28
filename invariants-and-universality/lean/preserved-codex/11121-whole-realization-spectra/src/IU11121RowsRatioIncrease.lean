import IU11121RowsStretch
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}

theorem raise_ratio {a d x y b : Iℕ V}
    (le : d ≤ a) (h : a*x ≤ b*y) : (a+1)*(d*x) ≤ b*(y*(d+1)) := by
  calc
    _ = (a*d+d)*x := by ring
    _ ≤ (a*d+a)*x := mul_le_mul_of_nonneg_right (add_le_add_right le _) (ProductSpace.N.nonneg _)
    _ = (a*x)*(d+1) := by ring
    _ ≤ (b*y)*(d+1) := mul_le_mul_of_nonneg_right h (ProductSpace.N.nonneg _)
    _ = _ := by ring

theorem mass_increase (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (fail : ∀ s, V.mem s T → ¬Sustains V κ N p T s δ.val (δ+1).val)
    (dp : 0 < δ) (le : δ ≤ α)
    (h : Sustains V κ N p T r α.val β.val) :
    Sustains V κ N p T r (α+1).val β.val := by
  intro l ml
  have mr := tree.2.1
  obtain ⟨_,_,k,_,_,_,_,nd,_⟩ := tree.2.2 _ mr
  let t : Iℕ V := ⟨l,ml⟩
  let w : Iℕ V := ⟨k,nd.1⟩
  let L := t + w
  have tl : t ≤ L := le_add_of_nonneg_right (ProductSpace.N.nonneg _)
  have wl : w ≤ L := le_add_of_nonneg_left (ProductSpace.N.nonneg _)
  obtain ⟨j,lj,ceiling⟩ := failure_ceiling std sc fail (L+1)
  obtain ⟨f,b,tr,lo⟩ := (attain_read mr).mp (h _ j.num)
  have bd := ceiling f b tr
  rw [next_val] at bd
  have sub : V.sub L.val j.val := ProductSpace.N.sub.mp ((step_le.mp lj).le)
  obtain ⟨u,tu,eq⟩ := scale_truncation std sc tree tr dp sub bd
  have mk := ProductSpace.N.lt.mp (lt_of_le_of_lt wl (plus_incr L ProductSpace.N.one_pos))
  rw [next_val] at mk
  refine attain_mono ((attain_read mr).mpr ⟨u,_,tu,?_⟩) (ProductSpace.N.sub.mp tl)
  rw [eq _ _ mr nd mk,number_val,number_val]
  exact raise_ratio le lo

theorem high_node (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (pos : InternalTree.Positive V.toSets κ N p T r) (dp : 0 < δ) :
    ∃ s, V.mem s T ∧ Sustains V κ N p T s δ.val (δ+1).val := by
  by_contra! fail
  obtain ⟨m,_,base⟩ := positive_mass tree.2.1 pos δ
  let b := δ*m
  have dom := V.induct (push N (push p (push T (push r (push δ.val (V.env b.val))))))
    (fun z => ∃ a, NatAdd V.toSets (z 5) (z 0) a ∧
      Sustains V κ (z 1) (z 2) (z 3) (z 4) a (z 6))
    (D.some ((codeNatAdd V 6 1 0).both (dSustains std κ 2 3 4 5 0 7)))
  have all : ∀ i : Iℕ V, Sustains V κ N p T r (δ+i).val b.val := by
    intro i
    obtain ⟨a,ha,h⟩ := dom ⟨δ.val,(add_iff (A:=δ) (B:=0)).mpr (by rw [add_zero]),base⟩ (by
      rintro j mj ⟨x,ad,ih⟩
      let n : Iℕ V := ⟨j,mj⟩
      have eq := (add_iff (A:=δ) (B:=n)).mp ad
      subst x
      change Sustains V κ N p T r (δ+n).val b.val at ih
      have step := mass_increase std sc tree fail dp
        (le_add_of_nonneg_right (ProductSpace.N.nonneg n)) ih
      exact ⟨(δ+n+1).val,by
        change NatAdd V.toSets δ.val (V.succ n.val) (δ+n+1).val
        rw [← next_val,add_iff,add_assoc],step⟩) _ i.num
    exact (add_iff (A:=δ) (B:=i)).mp ha ▸ h
  have bad := sustain_le tree.2.1 (all b)
  rw [add_comm] at bad
  exact (plus_incr b dp).not_ge bad

end
end IU11121.Spectra.FreshRows

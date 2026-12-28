import IU11121RowsDigitRestriction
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
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

def JointBits (V : ZFCModel.{0}) (d a K : V.obj) :=
  ∀ z, V.mem z K ↔ ∃ i j, V.mem i a ∧ V.mem j (V.succ (V.app d i)) ∧ z = V.ordered i j

theorem dJointBits (std : StandardApp V) (d a K : Nat) :
    V.D (fun z => JointBits V (z d) (z a) (z K)) := by
  unfold JointBits
  solveTree11121 std

theorem joint_bits (std : StandardApp V) (md : V.Map d V.omega V.omega)
    (sub : V.sub a V.omega) : ∃ K, JointBits V d a K := by
  obtain ⟨A,pr⟩ := V.cartesian V.omega V.omega
  obtain ⟨K,rd⟩ := V.cut A (push a (V.env d))
    (fun z => ∃ i j, V.mem i (z 1) ∧ V.mem j (V.succ (V.app (z 2) i)) ∧ z 0 = V.ordered i j)
    (by solveTree11121 std)
  refine ⟨K,fun z => (rd _).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨i,j,mi,mj,rfl⟩
  exact (pr _).mpr ⟨i,j,sub _ mi,V.omega_ord.1 _
    (V.laws.infinity.1.2 _ (md.2 _ (sub _ mi)).1) _ mj,rfl⟩

theorem joint_mono (dom : JointBits V d a J) (dom' : JointBits V d b K)
    (ab : V.sub a b) : V.sub J K := by
  intro z mz
  obtain ⟨i,j,mi,mj,eq⟩ := (dom _).mp mz
  exact (dom' _).mpr ⟨i,j,ab _ mi,mj,eq⟩

theorem joint_in (dom : BitDomain V d a J) (dom' : JointBits V d b K)
    (ab : V.sub a b) : V.sub J K := by
  intro z mz
  obtain ⟨i,j,mi,mj,eq⟩ := (dom _).mp mz
  exact (dom' _).mpr ⟨i,j,ab _ mi,(V.mem_succ _ _).mpr (.inl mj),eq⟩

theorem finite_joint (md : V.Map d V.omega V.omega) (ma : V.mem a V.omega)
    (dom : JointBits V d a K) : FiniteSet V K := by
  obtain ⟨p,mp,read⟩ := restrict_map md (V.omega_ord.1 _ ma)
  obtain ⟨b,bound⟩ := numeric_image_bound (finite_num V ma) mp
  obtain ⟨H,pr⟩ := V.cartesian a b.val
  apply fin_sub (finite_prod (finite_num V ma) b.finite pr)
  intro z mz
  obtain ⟨i,j,mi,mj,eq⟩ := (dom _).mp mz
  have hi := bound i mi
  rw [read _ mi] at hi
  refine (pr _).mpr ⟨i,j,mi,?_,eq⟩
  rcases (V.mem_succ _ _).mp mj with lt|rfl
  · exact (ord_mem V.omega_ord b.num).1 _ hi _ lt
  exact hi

theorem joint_out (dom : JointBits V d a K) (mi : V.mem i a) :
    V.mem (V.ordered i (V.app d i)) K :=
  (dom _).mpr ⟨i,_,mi,(V.mem_succ _ _).mpr (.inr rfl),rfl⟩

theorem not_input (dom : BitDomain V d a J) (i : V.obj) :
    ¬ V.mem (V.ordered i (V.app d i)) J := by
  intro m
  obtain ⟨u,v,_,mv,eq⟩ := (dom _).mp m
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
  exact not_self V _ mv

end
end IU11121.Spectra.FreshRows

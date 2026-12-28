import IU11121RowsJointBits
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

def JointCode (V : ZFCModel.{0}) (d C a J x y g : V.obj) :=
  (∃ f, V.Map f J V.two ∧ V.sub f g ∧ CodesDigits V d C a x f) ∧
    ∀ i, V.mem i a → V.app g (V.ordered i (V.app d i)) = V.app y i

theorem dJointCode (std : StandardApp V) (d C a J x y g : Nat) :
    V.D (fun z => JointCode V (z d) (z C) (z a) (z J) (z x) (z y) (z g)) := by
  unfold JointCode CodesDigits
  solveTree11121 std

theorem encode_joint (std : StandardApp V) (bk : DigitBook V N d C)
    (sub : V.sub a V.omega) (dom : BitDomain V d a J) (jb : JointBits V d a K)
    (dx : DigitWord V N a x) (my : V.Map y a V.two) :
    ∃ g, V.Map g K V.two ∧ JointCode V d C a J x y g := by
  obtain ⟨f,mf,cf⟩ := encode_digits std bk sub dom dx
  obtain ⟨R,rr⟩ := V.relate K V.two (push J (push f (push d (V.env y))))
    (fun z => (V.mem (z 0) (z 2) ∧ z 1 = V.app (z 3) (z 0)) ∨
      ∃ i, z 0 = V.ordered i (V.app (z 4) i) ∧ z 1 = V.app (z 5) i)
    (by solveTree11121 std)
  obtain ⟨g,mg,ev⟩ := select rr (by
    intro z mz
    obtain ⟨i,j,mi,mj,rfl⟩ := (jb _).mp mz
    rcases (V.mem_succ _ _).mp mj with lt|rfl
    · have m := (dom _).mpr ⟨i,j,mi,lt,rfl⟩
      exact ⟨_,(mf.2 _ m).1,.inl ⟨m,rfl⟩⟩
    exact ⟨_,(my.2 _ mi).1,.inr ⟨i,rfl,rfl⟩⟩)
  refine ⟨g,mg,⟨f,mf,(graph_sub mf mg (joint_in dom jb (fun _ m => m))).mpr ?_,cf⟩,?_⟩
  · intro z mz
    rcases ev _ (joint_in dom jb (fun _ m => m) _ mz) with eq|⟨i,eq,_⟩
    · exact eq.2
    exact (not_input dom i (eq ▸ mz)).elim
  intro i mi
  rcases ev _ (joint_out jb mi) with bad|⟨t,eq,out⟩
  · exact (not_input dom i bad.1).elim
  obtain rfl := (ordered_inj (M:=V) eq).1
  exact out

theorem decode_joint (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (bk : DigitBook V N d C) (sub : V.sub a V.omega)
    (dom : BitDomain V d a J) (jb : JointBits V d a K) (mg : V.Map g K V.two) :
    ∃ x y, DigitWord V N a x ∧ V.Map y a V.two ∧ JointCode V d C a J x y g := by
  have jk := joint_in dom jb (fun _ m => m)
  obtain ⟨f,mf,read⟩ := restrict_map mg jk
  obtain ⟨x,dx,xf⟩ := decode_digits std sc bk sub dom mf
  obtain ⟨S,ss⟩ := V.relate a V.two (push g (V.env d))
    (fun z => V.app (z 2) (V.ordered (z 0) (V.app (z 3) (z 0))) = z 1) (by solveTree11121 std)
  obtain ⟨y,my,ey⟩ := select ss (fun i mi => ⟨_,(mg.2 _ (joint_out jb mi)).1,rfl⟩)
  exact ⟨x,y,dx,my,⟨f,mf,(graph_sub mf mg jk).mpr (fun _ m => (read _ m).symm),xf⟩,ey⟩

end
end IU11121.Spectra.FreshRows

import IU13BSparseConcentrate

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B.ModelBT.Wadge IU16410.ZFCModel.Bank13B2
variable {κ δ μ V I L J Z g : M.obj}

def LargeTables (M : ZFCModel.{0}) (κ μ f g h : M.obj) :=
    ∃ X, M.mem X μ ∧ M.sub X κ ∧ ∃ i, M.mem i X ∧
      ∀ j, M.mem j X → M.app f i = M.app f j ∧ M.app g i = M.app g j ∧ M.app h i = M.app h j

theorem tables {b₀ : Prop} (u : Ultra M κ μ) (o : M.mem M.omega κ)
    (mf : M.Map f κ T) (mg : M.Map g κ L) (mh : M.Map h κ J)
    (ok : ∀ i, M.mem i κ → token M M.omega (M.app f i) b₀ ∧
      M.sub (M.app g i) (M.app f i) ∧ M.sub (M.app h i) (M.app f i)) :
    LargeTables M κ μ f g h := by
  obtain ⟨C,c,a⟩ := histories M
  have s : Small M κ C := ⟨_,o,c⟩
  have v (i) (hi : M.mem i κ) := a _ _ (ok i hi).1
  obtain ⟨X,x,w⟩ := sets u s mf v
  obtain ⟨Y,y,r⟩ := sets u s mg (fun i hi _ b => v i hi _ ((ok i hi).2.1 _ b))
  obtain ⟨Z,z,l⟩ := sets u s mh (fun i hi _ b => v i hi _ ((ok i hi).2.2 _ b))
  obtain ⟨D,d,p,q⟩ := u.inter _ _ x y
  obtain ⟨E,e,t,b⟩ := u.inter _ _ d z
  obtain ⟨i,k,_⟩ := u.free _ e M.empty
  exact ⟨_,e,u.sets _ e,i,k,fun j n =>
    ⟨w i j (p _ (t _ k)) (p _ (t _ n)),r i j (q _ (t _ k)) (q _ (t _ n)),l i j (b _ k) (b _ n)⟩⟩

end IU13B1.Sparse

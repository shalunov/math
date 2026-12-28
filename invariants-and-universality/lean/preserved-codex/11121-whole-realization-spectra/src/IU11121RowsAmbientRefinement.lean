import IU11121RowsAmbientInduction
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
variable {R : V.obj} {side : Bool}

theorem ambient_fraction {x y d k u b e : Iℕ V} (yp : 0 < y)
    (large : 2*d ≤ internalExp 2 k) (portion : y ≤ d*x)
    (loss : internalExp 2 k*e ≤ b) (est : x*b ≤ y*(u+e)) :
    1*b ≤ u*(2*d) := by
  have bound : b ≤ d*(u+e) := by
    apply cancel_pos_left _ yp
    calc
      _ ≤ d*x*b := mul_le_mul_of_nonneg_right portion (ProductSpace.N.nonneg _)
      _ = d*(x*b) := by ring
      _ ≤ d*(y*(u+e)) := mul_le_mul_of_nonneg_left est (ProductSpace.N.nonneg _)
      _ = _ := by ring
  have err := (mul_le_mul_of_nonneg_right large (ProductSpace.N.nonneg e)).trans loss
  apply le_of_add_le_add_right (a:=b)
  calc
    _ = 2*b := by ring
    _ ≤ 2*(d*(u+e)) := mul_le_mul_of_nonneg_left bound (ProductSpace.N.nonneg _)
    _ = u*(2*d)+2*d*e := by ring
    _ ≤ _ := add_le_add_right err _

theorem ambient_survival (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (norm : MinNorm V p T (1:Iℕ V).val)
    {k l d : Iℕ V} (nd : Node V.toSets κ N r k.val) (large : 2*d ≤ internalExp 2 k)
    (ct : AmbientCount V κ N p T B f g l.val) (below : k ≤ l)
    (yp : 0 < amountAt V g r) (portion : amountAt V g r ≤ d*amountAt V f r) :
    ∃ q, AvoidingTree V κ Φ N p r B (1:Iℕ V).val (2*d).val V.one l.val q := by
  obtain ⟨b,e,num,lvl⟩ := ambient_induction std sc tree norm ct below
  let m : Iℕ V := ⟨b,num.2.1⟩
  let t : Iℕ V := ⟨e,num.2.2.1⟩
  obtain ⟨bp,_,loss⟩ := (numbers_iff (a:=0) (d:=0) (t:=0) (k:=k) (e:=t) (b:=m)).mp num
  obtain ⟨x,y,u,hx,hy,good⟩ := lvl _ tree.2.1 nd
  let w : Iℕ V := ⟨u,good.1⟩
  rw [← map_at ct.good hx,← map_at ct.all hy,← num_recover (ct.good.2 _ tree.2.1).1,
    ← num_recover (ct.all.2 _ tree.2.1).1] at good
  obtain ⟨_,sv,est⟩ := (ambient_credit_iff (x:=amountAt V f r) (y:=amountAt V g r)
    (b:=m) (e:=t) (u:=w)).mp good
  have bound := ambient_fraction yp large portion loss est
  rcases sv with no|⟨q,U,⟨tr,ref,near,h⟩,att⟩
  · have z : w = 0 := ProductSpace.N.ext no
    rw [one_mul,z,zero_mul] at bound
    exact (bp.not_ge bound).elim
  exact ⟨q,U,tr,ref,near,attain_smaller tr.2.1 bp bound att,h⟩

theorem ambient_refinement (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r) (nn : Norms V.toSets T p)
    (norm : MinNorm V p T (1:Iℕ V).val)
    {k d : Iℕ V} (nd : Node V.toSets κ N r k.val) (large : 2*d ≤ internalExp 2 k)
    (survive : ∀ j : Iℕ V, ∃ (l : Iℕ V) (f g : V.obj), k ≤ l ∧ j ≤ l ∧
      AmbientCount V κ N p T B f g l.val ∧ 0 < amountAt V g r ∧
      amountAt V g r ≤ d*amountAt V f r) :
    ∃ q U, InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Refines V.toSets q p ∧
      InternalTree.Tree V.toSets κ Φ N q U r ∧ Disjoint V.toSets U B := by
  apply avoiding_limit std sc tree nn (α:=1) (β:=2*d) (δ:=1) ProductSpace.N.one_pos
  intro j mj
  obtain ⟨l,f,g,kl,jl,ct,yp,h⟩ := survive ⟨j,mj⟩
  obtain ⟨q,U,tr,ref,near,att,no⟩ := ambient_survival std sc tree norm nd large ct kl yp h
  have sub := ProductSpace.N.sub.mp jl
  exact ⟨q,U,tr,ref,near,attain_mono att sub,fun _ _ m n u => no _ _ m n (sub _ u)⟩

end
end IU11121.Spectra.FreshRows

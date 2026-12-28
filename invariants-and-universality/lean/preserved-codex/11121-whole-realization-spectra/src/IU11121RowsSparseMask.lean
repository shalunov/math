import IU11121RowsOutputBit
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

theorem growth_factor (h : Growth V.toSets α.val β.val γ.val) :
    maskFactor α * β ≤ γ := by
  unfold Growth at h
  rw [← num_val V 3] at h
  obtain ⟨a,b,c,w,r,s,t,u,z,x,y,v,_,_,_,_,hr,hs,ht,hu,hz,hx,_⟩ := h
  rw [add_iff] at hr
  subst r
  rw [binary_power] at hs
  subst s
  rw [binary_power] at ht
  subst t
  rw [← next_val,mul_iff] at hu
  subst u
  let d : Iℕ V := ⟨z,hx.2.1⟩
  have eq := ProductSpace.N.ext ((add_iff (B:=d)).mp hz)
  rw [eq]
  exact (mul_le_mul_of_nonneg_right (plus_incr (maskFactor α) ProductSpace.N.one_pos).le
    (ProductSpace.N.nonneg β)).trans (le_add_of_nonneg_right (ProductSpace.N.nonneg _))

theorem increasing_omega (mf : V.Map f V.omega V.omega)
    (step : ∀ i, V.mem i V.omega → V.sub (V.app f i) (V.app f (V.succ i)))
    (mi : V.mem i V.omega) (mj : V.mem j V.omega) (ij : V.sub i j) :
    V.sub (V.app f i) (V.app f j) := by
  have all (a) (ma : V.mem a V.omega) :
      ∀ x b c, V.mem x a → V.atPair f x b → V.atPair f a c → V.sub b c := by
    apply V.induct (V.env f)
      (fun z => ∀ x b c, V.mem x (z 0) → V.atPair (z 1) x b → V.atPair (z 1) (z 0) c → V.sub b c)
      (by sets16410) _ _ a ma
    · exact fun _ _ _ h => (V.laws.empty_spec _ h).elim
    intro n mn ih x b c xm fx fn
    change V.atPair f x b at fx
    change V.atPair f (V.succ n) c at fn
    rw [← map_at mf fn]
    refine join_sub (V:=V) ?_ (step n mn)
    rcases (V.mem_succ _ _).mp xm with l|e
    · exact ih _ _ _ l fx (mf.2 _ mn).2
    change x = n at e
    subst x
    rw [map_at mf fx]
    exact fun _ m => m
  let a : Iℕ V := ⟨i,mi⟩
  let b : Iℕ V := ⟨j,mj⟩
  rcases (show a ≤ b from ProductSpace.N.sub.mpr ij).eq_or_lt with e|lt
  · have t : i = j := congrArg Subtype.val e
    rw [t]
    exact fun _ m => m
  exact all j mj _ _ _ (ProductSpace.N.lt.mp lt) (mf.2 _ mi).2 (mf.2 _ mj).2

theorem sparse_mask (sc : Scale V.toSets Φ N) {k n : Iℕ V}
    (cr : Creature V.toSets .star Φ N k.val n.val g P) :
    maskFactor k * number V g ≤ number V (V.app N k.val) := by
  obtain ⟨i,mi,sum,bnd⟩ := cr.2.2.2.2.2.2 rfl
  obtain ⟨rr,_,gro,_,_,_,_,small,_⟩ := sc.2.2 _ k.num
  let row := V.app Φ k.val
  have step (j) (mj : V.mem j V.omega) : V.sub (V.app row j) (V.app row (V.succ j)) := by
    let a : Iℕ V := ⟨V.app row j,(rr.2 _ mj).1⟩
    let b : Iℕ V := ⟨V.app row (V.succ j),(rr.2 _ (V.laws.infinity.1.2 _ mj)).1⟩
    exact ProductSpace.N.sub.mp ((le_add_of_nonneg_right (a:=a)
      (ProductSpace.N.nonneg _)).trans (growth_room (α:=k) (β:=a) (γ:=b) (gro j mj)))
  let j : Iℕ V := ⟨i,mi⟩
  have e : k = n+j := ProductSpace.N.ext ((add_iff (B:=j)).mp sum)
  have jk : j ≤ k := (le_add_of_nonneg_left (a:=j) (ProductSpace.N.nonneg n)).trans_eq e.symm
  let a : Iℕ V := ⟨V.app row k.val,(rr.2 _ k.num).1⟩
  let b : Iℕ V := ⟨V.app row (V.succ k.val),(rr.2 _ (V.laws.infinity.1.2 _ k.num)).1⟩
  have ar := (sc.2.1.2 _ k.num).1
  have fg := mask_fin (finite_num V ar) cr.2.2.1
  have size : number V g ≤ a := (at_most_num fg a).mp (ZFCModel.trans (M:=V) bnd
    (sub_bound (increasing_omega rr step mi k.num (ProductSpace.N.sub.mp jk))))
  refine (mul_le_mul_of_nonneg_left size (ProductSpace.N.nonneg _)).trans
    ((growth_factor (α:=k) (β:=a) (γ:=b) (gro _ k.num)).trans ?_)
  rw [ProductSpace.N.sub,num_recover ar]
  exact (ord_mem V.omega_ord ar).1 _ small

end
end IU11121.Spectra.FreshRows

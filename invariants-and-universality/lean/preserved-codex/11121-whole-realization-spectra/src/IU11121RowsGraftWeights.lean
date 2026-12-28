import IU11121RowsCarriedTickets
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

theorem graft_local (std : StandardApp V) (sc : Scale V.toSets Φ N)
    {k c : Iℕ V} (nd : Node V.toSets κ N s k.val)
    (sp : Space V (arity V.toSets κ N k.val) F) (pf : V.sub P F)
    (pos : ∀ w, V.mem w P ↔ ∃ v, Child V.toSets κ N T s k.val v ∧ V.app v k.val = w)
    (mf : V.Map f T V.omega) (bd : ∀ v, V.mem v T → V.sub (V.app f v) β.val)
    (wx : WordTickets V κ N T f s k.val X)
    (fit : ∀ w, V.mem w Q ↔ V.mem w P ∧ V.sub g w ∧ ∃ i, V.atPair X w i)
    (credit : ∀ h, Check V.toSets κ N k.val g h → c ≤ maskFactor k * weightBelow V X h)
    (fd : ForkDomain V κ N T s k.val Q A)
    (ch : ∀ v, Child V.toSets κ N U s k.val v ↔ V.mem v A)
    (mu : V.Map u U V.omega) (bu : ∀ v, V.mem v U → V.sub (V.app u v) α.val)
    (root : V.app u s = (γ*c).val)
    (floor : ∀ v, V.mem v A →
      number V (V.app f v)*(γ*(number V F * maskFactor k)) ≤ number V (V.app u v)) :
    LocalBound V.toSets κ N U u s k.val g := by
  have newpos (w) : V.mem w Q ↔ ∃ v, Child V.toSets κ N U s k.val v ∧ V.app v k.val = w := by
    constructor
    · intro mw
      obtain ⟨v,cv,ev⟩ := (pos _).mp ((fit _).mp mw).1
      exact ⟨v,(ch _).mpr ((fd _).mpr ⟨cv,ev.symm ▸ mw⟩),ev⟩
    rintro ⟨v,cv,rfl⟩
    exact ((fd _).mp ((ch _).mp cv)).2
  obtain ⟨Y,wy,ty⟩ := word_tickets std κ newpos bu
  have fp := fin_sub (finite_space (finite_num V (arity_number sc κ k.num)) sp) pf
  have fy := ticket_fin (fin_sub fp (show V.sub Q P from fun _ m => ((fit _).mp m).1)) α.finite ty
  have tx : TicketSet V P β.val X := by
    intro z mz
    obtain ⟨v,i,cv,mi,rfl⟩ := (wx _).mp mz
    exact ⟨_,_,(pos _).mpr ⟨v,cv,rfl⟩,bd _ cv.1 _ mi,rfl⟩
  have fs : FiniteSet V (V.app u s) := root.symm ▸ (γ*c).finite
  apply (local_equivalence std sc nd wy fy fs bu sp).mpr
  intro h chk
  have transfer := carry_tickets std sc nd pos mf bd wx fit chk.2.1 fd ch mu bu floor wy
    (ticket_fin fp β.finite tx) fy
  rw [root,number_val]
  calc
    _ ≤ number V F * (γ*(maskFactor k * weightBelow V X h)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (credit _ chk)
        (ProductSpace.N.nonneg _)) (ProductSpace.N.nonneg _)
    _ = weightBelow V X h * (γ*(number V F * maskFactor k)) := by ring
    _ ≤ _ := transfer

theorem lift_branch_local (cut : RootSlice V U q v T p)
    (values : RootSlice V U u v T f) (mx : V.mem x T)
    (old : LocalBound V.toSets κ N T f x k g) :
    LocalBound V.toSets κ N U u x k g := by
  intro h check
  obtain ⟨D,S,dc,ct,P,pr,le⟩ := old h check
  refine ⟨D,S,dc,?_,P,?_,le⟩
  · intro z
    rw [ct]
    constructor
    · rintro ⟨w,i,cw,hw,mi,rfl⟩
      exact ⟨w,i,(slice_child cut mx).mp cw,hw,(values.2 _ cw.1) ▸ mi,rfl⟩
    rintro ⟨w,i,cw,hw,mi,rfl⟩
    have tw := (slice_child cut mx).mpr cw
    exact ⟨w,i,tw,hw,(values.2 _ tw.1).symm ▸ mi,rfl⟩
  rw [← values.2 x mx]
  exact pr

end
end IU11121.Spectra.FreshRows

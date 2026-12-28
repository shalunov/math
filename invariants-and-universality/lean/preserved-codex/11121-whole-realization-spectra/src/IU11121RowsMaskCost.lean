import IU11121RowsTicketCode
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

def MaskCost (V : ZFCModel.{0}) (m X g k t y : V.obj) :=
  ∃ h n w a b c, Mask V.toSets m h ∧ V.sub g h ∧ WeightGraph V X h n w ∧
    NatMul V.toSets k w a ∧ NatAdd V.toSets k n b ∧ NatMul V.toSets b t c ∧
    NatAdd V.toSets y a c

theorem dMaskCost (V : ZFCModel.{0}) (m X g k t y : Nat) :
    V.D (fun z => MaskCost V (z m) (z X) (z g) (z k) (z t) (z y)) := by
  unfold MaskCost
  repeat' first | apply codeMask | apply D.sub | apply dWeightGraph | apply codeNatMul | apply codeNatAdd | apply D.some | apply D.both

theorem cost_read (mf : FiniteSet V m) (fx : FiniteSet V X) :
    MaskCost V m X g α.val β.val δ.val ↔
      ∃ h, Mask V.toSets m h ∧ V.sub g h ∧
        δ + α * weightBelow V X h = (α + number V h) * β := by
  constructor
  · rintro ⟨h,n,w,a,b,c,ms,su,wt,ma,ab,mb,ac⟩
    obtain ⟨rfl,rfl⟩ := (weight_graph fx (mask_fin mf ms)).mp wt
    rw [mul_iff] at ma
    rw [add_iff] at ab
    subst a b
    rw [mul_iff] at mb
    subst c
    exact ⟨h,ms,su,ProductSpace.N.ext (add_iff.mp ac).symm⟩
  rintro ⟨h,ms,su,eq⟩
  exact ⟨_,_,_,_,_,_,ms,su,(weight_graph fx (mask_fin mf ms)).mpr ⟨rfl,rfl⟩,
    mul_iff.mpr rfl,add_iff.mpr rfl,mul_iff.mpr rfl,add_iff.mpr (congrArg Subtype.val eq.symm)⟩

theorem cost_witness (mf : FiniteSet V m) (sp : Space V m F) (bf : FiniteSet V b)
    (ts : TicketSet V F b X) (ms : Mask V.toSets m h) (su : V.sub g h)
    (α : Iℕ V) (eq : β = number V F * number V b) :
    ∃ δ : Iℕ V, MaskCost V m X g α.val β.val δ.val ∧
      δ + α * weightBelow V X h = (α + number V h) * β := by
  have le : α * weightBelow V X h ≤ (α + number V h) * β :=
    mul_le_mul (le_add_of_nonneg_right (ProductSpace.N.nonneg _))
      ((weight_bound mf sp bf ts ms).trans_eq eq.symm) (ProductSpace.N.nonneg _) (ProductSpace.N.nonneg _)
  obtain ⟨δ,e⟩ := internal_gap le
  rw [add_comm _ δ] at e
  exact ⟨δ,(cost_read mf (ticket_fin (finite_space mf sp) bf ts)).mpr ⟨h,ms,su,e.symm⟩,e.symm⟩

theorem cost_minimum (mf : FiniteSet V m) (sp : Space V m F) (bf : FiniteSet V b)
    (ts : TicketSet V F b X) (ms : Mask V.toSets m g)
    (α : Iℕ V) (eq : β = number V F * number V b) :
    ∃ s, Mask V.toSets m s ∧ V.sub g s ∧
      ∀ h, Mask V.toSets m h → V.sub g h →
        α * weightBelow V X h + number V s * β ≤ α * weightBelow V X s + number V h * β := by
  obtain ⟨S,read⟩ := V.cut V.omega (push m (push X (push g (push α.val (V.env β.val)))))
    (fun z => MaskCost V (z 1) (z 2) (z 3) (z 4) (z 5) (z 0)) (dMaskCost V 1 2 3 4 5 0)
  obtain ⟨δ,cd,_⟩ := cost_witness mf sp bf ts ms (fun _ l => l) α eq
  obtain ⟨y,my,least⟩ := V.laws.foundation S (nonempty_set ((read _).mpr ⟨δ.num,cd⟩))
  obtain ⟨oy,cy⟩ := (read _).mp my
  let γ : Iℕ V := ⟨y,oy⟩
  obtain ⟨s,ms',gs,e⟩ := (cost_read (g:=g) (α:=α) (β:=β) (δ:=γ)
    mf (ticket_fin (finite_space mf sp) bf ts)).mp cy
  refine ⟨s,ms',gs,?_⟩
  intro h mh gh
  obtain ⟨ε,ce,f⟩ := cost_witness mf sp bf ts mh gh α eq
  have le : γ ≤ ε := le_of_not_gt fun lt =>
    least _ (ProductSpace.N.lt.mp lt) ((read _).mpr ⟨ε.num,ce⟩)
  apply le_of_add_le_add_left (a:=α*β)
  calc
    _ = α * weightBelow V X h + (α + number V s) * β := by ring
    _ = γ + α * weightBelow V X h + α * weightBelow V X s := by rw [← e]; ring
    _ ≤ ε + α * weightBelow V X h + α * weightBelow V X s :=
      add_le_add_left (add_le_add_left le _) _
    _ = _ := by rw [f]; ring

end
end IU11121.Spectra.FreshRows

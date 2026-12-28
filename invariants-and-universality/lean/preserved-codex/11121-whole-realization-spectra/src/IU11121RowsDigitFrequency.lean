import IU11121RowsOrdinaryLabels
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

variable {a₀ b₀ c₀ : V.obj → Iℕ V}

def ChangeDigit (V : ZFCModel.{0}) (x y k i : V.obj) :=
  V.app y k = i ∧ ∀ t, t ≠ k → V.app x t = V.app y t

def VariableDigit (V : ZFCModel.{0}) (X K k : V.obj) :=
  (∀ x, V.mem x X → V.mem (V.app x k) K) ∧
    (∀ x, V.mem x X → ∀ i, V.mem i K → ∃ y, V.mem y X ∧ ChangeDigit V x y k i) ∧
    ∀ x y, V.mem x X → V.mem y X → (∀ t, V.app x t = V.app y t) → x = y

theorem variable_frequency (std : StandardApp V)
    (fx : FiniteSet V X) (fk : FiniteSet V K) (var : VariableDigit V X K k) (sub : V.sub u K) :
    ∃ E, (∀ x, V.mem x E ↔ V.mem x X ∧ V.mem (V.app x k) u) ∧
      number V K * number V E ≤ number V u * number V X := by
  obtain ⟨E,rd⟩ := V.cut X (push k (V.env u))
    (fun z => V.mem (V.app (z 0) (z 1)) (z 2)) (by solveTree11121 std)
  have read (x) : V.mem x E ↔ V.mem x X ∧ V.mem (V.app x k) u := rd _
  have fe := fin_sub fx (show V.sub E X from fun _ m => ((read _).mp m).1)
  have fu := fin_sub fk sub
  obtain ⟨A,pa⟩ := V.cartesian K E
  obtain ⟨B,pb⟩ := V.cartesian u X
  refine ⟨E,read,?_⟩
  rw [← prod_count fk fe pa,← prod_count fu fx pb]
  apply (number_le (finite_prod fk fe pa) (finite_prod fu fx pb)).mp
  obtain ⟨R,rr⟩ := V.relate A B (push k (push E (V.env X)))
    (fun z => ∃ i x y a, z 0 = V.ordered i x ∧ V.mem x (z 3) ∧ V.mem y (z 4) ∧
      a = V.app x (z 2) ∧ z 1 = V.ordered a y ∧ ChangeDigit V x y (z 2) i)
    (by unfold ChangeDigit;solveTree11121 std)
  obtain ⟨f,mf,ev⟩ := select rr (by
    intro z mz
    obtain ⟨i,x,mi,mx,e⟩ := (pa _).mp mz
    obtain ⟨tx,ax⟩ := (read _).mp mx
    obtain ⟨y,my,c⟩ := var.2.1 _ tx _ mi
    exact ⟨_,(pb _).mpr ⟨_,_,ax,my,rfl⟩,i,x,y,_,e,mx,my,rfl,rfl,c⟩)
  have rule (z) (mz : V.mem z A) : ∃ i x y, z = V.ordered i x ∧ V.mem x X ∧
      V.app f z = V.ordered (V.app x k) y ∧ ChangeDigit V x y k i := by
    obtain ⟨i,x,y,_,e,mx,_,rfl,q,c⟩ := ev _ mz
    exact ⟨i,x,y,e,((read _).mp mx).1,q,c⟩
  refine ⟨f,mf,?_⟩
  intro z w mz mw eq
  obtain ⟨i,x,y,ez,mx,px,yi,xy⟩ := rule _ mz
  obtain ⟨j,a,b,ew,ma,pa,bj,ab⟩ := rule _ mw
  obtain ⟨ak,rfl⟩ := ordered_inj (M:=V) (px.symm.trans (eq.trans pa))
  have xa := var.2.2 _ _ mx ma (by
    intro t
    by_cases e : t = k
    · rw [e];exact ak
    exact (xy _ e).trans (ab _ e).symm)
  rw [ez,ew,xa,yi.symm.trans bj]

end
end IU11121.Spectra.FreshRows

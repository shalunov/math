import IU11121RowsRefresh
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

variable {n₀ : Iℕ V}
variable {car : V.obj}

theorem PreparedTree.condition (ready : PreparedTree V κ Φ N car p r n₀) :
    InternalTree.Condition V.toSets κ Φ N p := by
  obtain ⟨T,tr,nn,_,ms,_⟩ := ready
  exact ⟨T,r,tr,nn,sustained_positive tr.2.1 (next_pos _) ms⟩

theorem PreparedTree.root (a : PreparedTree V κ Φ N car p r α)
    (b : PreparedTree V κ Φ N car p s β) : r = s := by
  obtain ⟨T,t,_⟩ := a
  obtain ⟨U,u,_⟩ := b
  have mr := refined_domain u t (InternalTree.refl _ _) _ t.2.1
  have ms := refined_domain t u (InternalTree.refl _ _) _ u.2.1
  exact V.laws.ext _ _ fun _ => ⟨(t.2.2 _ ms).1 _,(u.2.2 _ mr).1 _⟩

def PreparedRun (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N car r f : V.obj) :=
  (∃ Y, V.Map f V.omega Y) ∧ ∀ i : Iℕ V,
    PreparedTree V κ Φ N car (V.app f i.val) r i ∧
    ∀ j, V.mem j i.val → Guarded V (V.app f i.val) (V.app f j) j

theorem prepared_limit (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (run : PreparedRun V κ Φ N car r f) :
    ∃ q, InternalTree.Condition V.toSets κ Φ N q ∧
      ∀ i : Iℕ V, Guarded V q (V.app f i.val) i.val := by
  obtain ⟨R,rel⟩ := V.relate V.omega (V.power car) (V.env car) (fun z => z 1 = z 2)
    (by sets16410)
  obtain ⟨F,_,eq⟩ := select rel (by
    intro i _
    exact ⟨car,(V.laws.power_spec _ _).mpr fun _ m => m,rfl⟩)
  have good : FusionRun V κ Φ N (V.app f (0:Iℕ V).val) r F f := by
    refine ⟨run.1,fun i => ⟨?_,(run.2 i).2⟩⟩
    have back : InternalTree.Refines V.toSets (V.app f i.val) (V.app f (0:Iℕ V).val) := by
      rcases eq_or_lt_of_le (ProductSpace.N.nonneg i) with e|hi
      · rw [e]; exact InternalTree.refl _ _
      exact ((run.2 i).2 _ (ProductSpace.N.lt.mp hi)).1
    obtain ⟨T,tr,nn,_,ms,l,ml,df⟩ := (run.2 i).1
    rw [show V.app F i.val = car from eq _ i.num]
    exact ⟨T,tr,nn,back,ms,l,ml,change_decisions df back le_rfl (fun _ m => m)⟩
  obtain ⟨q,_,_,_,_,cq,_,guard⟩ := fusion_limit std sc good
  exact ⟨q,cq,guard⟩

end
end IU11121.Spectra.FreshRows

import IU11121RowsTable
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem fixed_node (sp : Subproduct R R' p) (cs : CodeSupport R')
    (sq : ProdSet V.toSets V.omega V.omega Q) (cube : ProdSet V.toSets V.omega Q U)
    (mf : V.Map f V.omega Q) (onto : V.Onto f V.omega Q)
    (eq : Identical R R' Q U A₁ B₁ C₁ A₂ B₂ C₂)
    (rank : Ranked W C₁) (tv : Truth W A₁ B₁ C₁ x₁ y₁ v₁)
    (bd : Bounded W' G₂ (R'.old f) A₂ B₂ C₂) (hn : V.mem n V.omega) :
    ∃ d, V.mem d V.omega ∧ FixedAt R R' f G₂ A₂ B₂ C₂ x₁ y₁ v₁ n d := by
  obtain ⟨T,recF⟩ := fixed_table sp cs sq mf G₂ A₂ B₂ C₂ x₁ y₁ v₁
  have solve : ∀ i, W.mem i W.omega → ∃ d, W.mem d W.omega ∧ W.atPair T i d := by
    apply stabilize rank (fixed_increases recF)
    intro i hi child
    obtain ⟨m,hm,rfl⟩ := nat_old R hi
    have choose (b : V.obj) (hb : V.mem b V.omega) :
        ∃ d, V.mem d V.omega ∧ V.sub b d ∧
         ∀ j, V.mem j b → W.atPair C₁ (R.old m) (R.old j) →
           FixedAt R R' f G₂ A₂ B₂ C₂ x₁ y₁ v₁ j d := by
      obtain ⟨d,hd,sub,test⟩ := child _ ((old_nat R _).mpr hb)
      obtain ⟨a,ha,rfl⟩ := nat_old R hd
      exact ⟨a,ha,sub_old R sub,fun j hj e =>
        (recF _ _ (V.omega_ord.1 _ hb _ hj) ha).mp (test _ ((lift_mem R _ _).mpr hj) e)⟩
    obtain ⟨d,hd,fix⟩ := stable_from_children mf onto cube eq tv bd hm choose
    exact ⟨_,(old_nat R _).mpr hd,(recF _ _ hm hd).mpr fix⟩
  obtain ⟨e,he,hit⟩ := solve _ ((old_nat R _).mpr hn)
  obtain ⟨d,hd,rfl⟩ := nat_old R he
  exact ⟨_,hd,(recF _ _ hn hd).mp hit⟩

def Contact {V W W' : ZFCModel.{0}} {k l : V.obj}
    (R : RandomOver V W k) (R' : RandomOver V W' l)
    (f : V.obj) (G : W'.obj) (x y : W.obj) :=
  ∀ d, V.mem d V.omega → ∃ x' y', W'.atPair G x' y' ∧
    Near R R' f d x x' ∧ Near R R' f d y y'

theorem contact_reads {i₁ a₁ : W.obj} {i₂ a₂ : W'.obj}
    (sp : Subproduct R R' p) (cs : CodeSupport R')
    (sq : ProdSet V.toSets V.omega V.omega Q) (cube : ProdSet V.toSets V.omega Q U)
    (mf : V.Map f V.omega Q) (onto : V.Onto f V.omega Q)
    (eq : Identical R R' Q U A₁ B₁ C₁ A₂ B₂ C₂)
    (rank : Ranked W C₁) (hn : V.mem n V.omega)
    (dec : Decodes W i₁ A₁ B₁ C₁ (R.old n) a₁)
    (dec' : Decodes W' i₂ A₂ B₂ C₂ (R'.old n) a₂)
    (bd : Bounded W' G₂ (R'.old f) A₂ B₂ C₂)
    (inside : ∀ x y, W'.atPair G₂ x y → W'.mem x i₂ ∧ W'.mem y i₂)
    (hx : W.mem x₁ i₁) (hy : W.mem y₁ i₁)
    (near : Contact R R' f G₂ x₁ y₁) :
    ∃ x y, W'.atPair G₂ x y ∧ (W.atPair a₁ x₁ y₁ ↔ W'.atPair a₂ x y) := by
  obtain ⟨v,tv,rd⟩ := dec _ _ hx hy
  obtain ⟨d,hd,fix⟩ := fixed_node sp cs sq cube mf onto eq rank tv bd hn
  obtain ⟨x,y,xy,nx,ny⟩ := near d hd
  obtain ⟨mx,my⟩ := inside x y xy
  obtain ⟨w,tw,rd'⟩ := dec' _ _ mx my
  exact ⟨x,y,xy,rd.symm.trans ((fix _ _ _ xy tw nx ny).trans rd')⟩

end
end IU11121.Spectra.FreshRows

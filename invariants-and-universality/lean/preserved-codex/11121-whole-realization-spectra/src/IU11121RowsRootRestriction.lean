import IU11121RowsDeepRatio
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

def RootSlice (V : ZFCModel.{0}) (T p s U q : V.obj) :=
  (∀ v, V.mem v U ↔ V.mem v T ∧ V.sub s v) ∧
  (∀ v, V.mem v U → V.app q v = V.app p v)

theorem slice_child (rs : RootSlice V T p s U q) (mu : V.mem u U) :
    Child V.toSets κ N U u k v ↔ Child V.toSets κ N T u k v :=
  ⟨fun h => ⟨((rs.1 _).mp h.1).1,h.2⟩,fun h =>
    ⟨(rs.1 _).mpr ⟨h.1,join_sub (V:=V) ((rs.1 _).mp mu).2 h.2.2⟩,h.2⟩⟩

theorem slice_cell (rs : RootSlice V T p s U q) (mu : V.mem u U) :
    InternalTree.Cell V.toSets q u k n g P ↔ InternalTree.Cell V.toSets p u k n g P := by
  unfold InternalTree.Cell
  rw [rs.2 _ mu]

theorem slice_tree (tree : InternalTree.Tree V.toSets κ Φ N p T r) (ms : V.mem s T) :
    ∃ U q, RootSlice V T p s U q ∧ InternalTree.Tree V.toSets κ Φ N q U s ∧
      InternalTree.Refines V.toSets q p := by
  obtain ⟨U,ru⟩ := V.cut T (V.env s) (fun z => V.sub (z 1) (z 0)) (by sets16410)
  obtain ⟨B,pm⟩ := tree.1
  obtain ⟨q,qm,eq⟩ := restrict_map pm (show V.sub U T from fun _ l => ((ru _).mp l).1)
  have rs : RootSlice V T p s U q := ⟨ru,eq⟩
  refine ⟨U,q,rs,⟨⟨B,qm⟩,(ru _).mpr ⟨ms,fun _ l => l⟩,?_⟩,?_⟩
  · intro u mu
    obtain ⟨tu,su⟩ := (rs.1 _).mp mu
    obtain ⟨_,close,k,n,g,P,cell,nd,cr,pos⟩ := tree.2.2 _ tu
    refine ⟨su,?_,k,n,g,P,(slice_cell rs mu).mpr cell,nd,cr,?_⟩
    · intro v i nv sv vu
      exact (rs.1 _).mpr ⟨close _ _ nv (join_sub (V:=V) (tree.2.2 _ ms).1 sv) vu,sv⟩
    intro w
    rw [pos]
    exact exists_congr fun v => and_congr_left fun _ => (slice_child rs mu).symm
  rintro u ⟨x,hx⟩
  have mu := (pair_domain qm hx).1
  refine ⟨⟨_,(pm.2 _ ((rs.1 _).mp mu).1).2⟩,?_⟩
  intro k n g P cell
  exact ⟨n,g,P,(slice_cell rs mu).mp cell,fun _ l => l,fun _ l => l,fun _ l => l⟩

theorem slice_norms (rs : RootSlice V T p s U q) (norm : Norms V.toSets T p) :
    Norms V.toSets U q := by
  intro m mm
  obtain ⟨L,ml,step⟩ := norm _ mm
  exact ⟨L,ml,fun u k n g P mu cell => step u k n g P ((rs.1 _).mp mu).1
    ((slice_cell rs mu).mp cell)⟩

end
end IU11121.Spectra.FreshRows

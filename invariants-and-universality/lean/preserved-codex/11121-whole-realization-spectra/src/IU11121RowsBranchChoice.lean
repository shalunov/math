import IU11121RowsBranchForm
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

theorem pair_components (pr : V.Product X Y C) (mf : V.Map f A C) :
    ∃ π τ, V.Map π A X ∧ V.Map τ A Y ∧
      ∀ v, V.mem v A → V.app f v = V.ordered (V.app π v) (V.app τ v) := by
  obtain ⟨r,rr⟩ := V.relate A X (V.env f)
    (fun z => ∃ y w, V.atPair (z 2) (z 0) w ∧ w = V.ordered (z 1) y) (by sets16410)
  obtain ⟨s,ss⟩ := V.relate A Y (V.env f)
    (fun z => ∃ x w, V.atPair (z 2) (z 0) w ∧ w = V.ordered x (z 1)) (by sets16410)
  obtain ⟨π,mp,ev⟩ := select rr (by
    intro v mv
    obtain ⟨x,y,mx,_,e⟩ := (pr _).mp (mf.2 _ mv).1
    exact ⟨x,mx,y,_,(mf.2 _ mv).2,e⟩)
  obtain ⟨τ,mt,et⟩ := select ss (by
    intro v mv
    obtain ⟨x,y,_,my,e⟩ := (pr _).mp (mf.2 _ mv).1
    exact ⟨y,my,x,_,(mf.2 _ mv).2,e⟩)
  refine ⟨π,τ,mp,mt,?_⟩
  intro v mv
  obtain ⟨y,_,py,ey⟩ := ev _ mv
  obtain ⟨x,_,px,ex⟩ := et _ mv
  have a : V.app f v = V.ordered (V.app π v) y := (map_at mf py).trans ey
  have b : V.app f v = V.ordered x (V.app τ v) := (map_at mf px).trans ex
  exact ((ordered_inj (M:=V) (a.symm.trans b)).2) ▸ a

theorem branch_choice (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (good : ∀ v, V.mem v A → V.app f v ≠ V.empty)
    (all : ∀ v, V.mem v A → BranchSuccess V κ Φ N p B R l m v (V.app f v) b side) :
    ∃ π τ, ∀ v, V.mem v A →
      BranchForm V κ Φ N p B R l m v (V.app π v) (V.app τ v) side ∧
        BranchMass V κ N l v (V.app π v) (V.app τ v) (V.app f v) b side := by
  obtain ⟨H,nh⟩ := all_nodes std κ sc
  obtain ⟨J,pj⟩ := V.cartesian H (tower V V.omega 10)
  obtain ⟨C,pr⟩ := V.cartesian (V.power J) (V.power T)
  obtain ⟨t,rt⟩ := V.relate A C
    (push Φ (push N (push p (push B (push R (push l (push m (push f (V.env b)))))))))
    (fun z => ∃ q U a, z 1 = V.ordered q U ∧ a = V.app (z 9) (z 0) ∧
      BranchForm V κ (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 0) q U side ∧
      BranchMass V κ (z 3) (z 7) (z 0) q U a (z 10) side)
    (by repeat' first | apply dBranchForm std | apply dBranchMass std | apply D.orderedEq | apply D.some | apply D.both | apply lifteq | apply tApp std | apply tIndex)
  obtain ⟨g,mg,ev⟩ := select rt (by
    intro v mv
    obtain ⟨q,U,h,mass⟩ := (all _ mv).resolve_left (good _ mv)
    have box := shaped_bounded sc pj nh (tree_shaped h.1)
    have sub := refined_domain tree h.1 h.2.1
    exact ⟨_,(pr _).mpr ⟨q,U,(V.laws.power_spec _ _).mpr box,(V.laws.power_spec _ _).mpr sub,rfl⟩,
      q,U,_,rfl,rfl,h,mass⟩)
  obtain ⟨π,τ,_,_,eq⟩ := pair_components pr mg
  refine ⟨π,τ,?_⟩
  intro v mv
  obtain ⟨q,U,a,e,rfl,h⟩ := ev _ mv
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) ((eq _ mv).symm.trans e)
  exact h

end
end IU11121.Spectra.FreshRows

import IU11121RowsLabelExistence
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


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

def StemClash (V : ZFCModel.{0}) (x y : V.obj) :=
  ∃ i u v, V.atPair x i u ∧ V.atPair y i v ∧ u ≠ v

theorem clash_of_ne (mx : V.Map x A B) (my : V.Map y A B) (ne : x ≠ y) :
    StemClash V x y := by
  by_contra no
  exact ne (V.map_ext mx my fun i mi => Classical.byContradiction fun bad =>
    no ⟨_,_,_,(mx.2 i mi).2,(my.2 i mi).2,bad⟩)

theorem StemClash.down (bc : BaseChange V W ι) (h : StemClash W (ι x) (ι y)) : StemClash V x y := by
  obtain ⟨i,u,v,a,b,ne⟩ := h
  obtain ⟨j,r,t,rfl,rfl⟩ := bc.entry a
  obtain ⟨l,s,w,eq,rfl⟩ := bc.entry b
  obtain rfl := bc.inject eq
  exact ⟨_,_,_,t,w,fun e => ne (congrArg ι e)⟩

theorem LevelLabels.distinct (sc : Scale V.toSets Φ N)
    (h : LevelLabels V κ Φ N q T k X F)
    (mx : V.mem x X) (my : V.mem y X) (ne : x ≠ y) : StemClash V x y := by
  obtain ⟨_,⟨_,_,_,_,_,_,level⟩,_⟩ := h
  exact clash_of_ne (node_map sc ((level _).mp mx).2)
    (node_map sc ((level _).mp my).2) ne

theorem LevelLabels.choose (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (h : LevelLabels V κ Φ N q T k X F) (mf : V.Map F X D)
    (cp : InternalTree.Condition V.toSets κ Φ N p) (pq : InternalTree.Refines V.toSets p q) :
    ∃ x b z U r, V.mem x X ∧ V.atPair T (V.app F x) b ∧
      InternalTree.Condition V.toSets κ Φ N z ∧ InternalTree.Tree V.toSets κ Φ N z U r ∧
      V.sub x r ∧ InternalTree.Refines V.toSets z p ∧ InternalTree.Refines V.toSets z b := by
  obtain ⟨mk,⟨Y,a,l,tr,na,lk,ev⟩,read⟩ := h
  obtain ⟨z,U,r,j,zp,cz,tz,_,nr,kj,_⟩ :=
    high_refinement std sc cp ⟨k,mk⟩ 0 ProductSpace.N.one_pos
  have zq := InternalTree.trans _ zp pq
  obtain ⟨x,nx,xr⟩ := node_truncate sc nr mk kj
  have mr := refined_domain tr tz zq _ tz.2.1
  have ax := node_compare sc na nx nr (tr.2.2 _ mr).1 xr lk
  have mx := (ev _).mpr ⟨(tr.2.2 _ mr).2.1 x k nx ax xr,nx⟩
  obtain ⟨b,pb,g⟩ := read _ _ (mf.2 _ mx).2
  exact ⟨x,b,z,U,r,mx,pb,cz,tz,xr,zp,g z U r tz zq xr⟩

end
end IU11121.Spectra.FreshRows

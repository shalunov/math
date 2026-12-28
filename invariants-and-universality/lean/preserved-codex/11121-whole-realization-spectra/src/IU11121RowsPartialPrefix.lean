import IU11121RowsSplitGround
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
variable {O : Forcing.Order V.toSets} {P : Presentation O} {G₀ : Set V.obj}

variable {κ : Measured.Kind} {φ : Formula}
open IU11121.InternalTree
variable {c₀ e₀ a₀ b₀ c₁ e₁ a₁ b₁ h₀ h₁ B₀ B₁ : V.obj}
variable {ψ : Formula}

variable {st : V.obj → Forcing.Stage V.toSets}
variable {D₀ : MeasuredIteration V Z J}

def Supported (V : ZFCModel.{0}) (J p : V.obj) :=
  ∃ s r, V.sub s J ∧ V.AtMost s V.omega ∧ V.Map p s r

theorem Supported.dom (m : Supported V J p) (h : Dom V.toSets p i) : V.mem i J := by
  obtain ⟨_,_,sub,_,mf⟩ := m
  obtain ⟨_,k⟩ := h
  exact sub _ (pair_domain mf k).1

theorem Supported.at (m : Supported V J p) (h : Dom V.toSets p i) :
    V.atPair p i (V.app p i) := by
  obtain ⟨_,_,_,_,mf⟩ := m
  obtain ⟨_,k⟩ := h
  exact (mf.2 _ (pair_domain mf k).1).2

theorem Supported.eval (m : Supported V J p) (h : V.atPair p i x) : V.app p i = x := by
  obtain ⟨_,_,_,_,mf⟩ := m
  exact map_at mf h

theorem prefix_dom (pr : Forcing.Prefix V.toSets p i r) :
    Dom V.toSets r j ↔ Dom V.toSets p j ∧ V.mem j i := by
  constructor
  · rintro ⟨a,h⟩
    have k := (prefix_at pr).mp h
    exact ⟨⟨a,k.1⟩,k.2⟩
  rintro ⟨⟨a,h⟩,m⟩
  exact ⟨a,(prefix_at pr).mpr ⟨h,m⟩⟩

theorem Supported.initial (m : Supported V J p) (pr : Forcing.Prefix V.toSets p i r) :
    Supported V i r := by
  obtain ⟨s,b,_,sm,mf⟩ := m
  obtain ⟨t,ht⟩ := V.cut s (V.env i) (fun z => V.mem (z 0) (z 1)) (by sets16410)
  have cut (x) : V.mem x t ↔ V.mem x s ∧ V.mem x i := ht x
  have sub : V.sub t s := fun _ mx => ((cut _).mp mx).1
  obtain ⟨g,mg,ev⟩ := restrict_map mf sub
  have pre : Forcing.Prefix V.toSets p i g := by
    intro z
    constructor
    · intro mz
      obtain ⟨j,mj,rfl⟩ := mg.1 _ mz
      rw [ev _ mj]
      exact ⟨(mf.2 _ (sub _ mj)).2,_,_,((cut _).mp mj).2,rfl⟩
    rintro ⟨mz,j,x,mj,rfl⟩
    have k : V.atPair p j x := mz
    have mt := (cut _).mpr ⟨(pair_domain mf k).1,mj⟩
    rw [← map_at mf k,← ev j mt]
    exact (mg.2 _ mt).2
  rw [unique_prefix V.laws pr pre]
  exact ⟨t,b,fun _ mx => ((cut _).mp mx).2,ZFCModel.trans (sub_bound sub) sm,mg⟩

theorem Supported.prefix_value (m : Supported V J p) (pr : Forcing.Prefix V.toSets p i r)
    (h : Dom V.toSets r j) : V.app r j = V.app p j :=
  (m.eval ((prefix_at pr).mp ((m.initial pr).at h)).1).symm

theorem same_prefix (pr : Forcing.Prefix V.toSets p i r) (sub : V.sub j i)
    (pu : Forcing.Prefix V.toSets p j u) : Forcing.Prefix V.toSets r j u := by
  obtain ⟨s,ps⟩ := prefix_exists V r j
  rw [unique_prefix V.laws pu (prefix_cut pr ps sub)]
  exact ps

theorem Supported.full (m : Supported V J p) : Forcing.Prefix V.toSets p J p := by
  obtain ⟨_,_,sub,_,mf⟩ := m
  intro z
  refine ⟨fun mz => ⟨mz,?_⟩,And.left⟩
  obtain ⟨i,mi,e⟩ := mf.1 _ mz
  exact ⟨i,_,sub _ mi,e⟩

end
end IU11121.Spectra.FreshRows

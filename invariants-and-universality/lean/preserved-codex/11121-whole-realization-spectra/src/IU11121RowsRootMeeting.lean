import IU11121RowsRootValue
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

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

theorem root_meeting (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (g₀ : Generic (InternalTree.order V.toSets κ Φ N) G₀) (mi : V.mem i V.omega) :
    ∃ p ∈ G₀, ∃ w, V.mem w (tower V V.omega 3) ∧ RootValue V p i w := by
  obtain ⟨P⟩ := tree_code std κ Φ N
  obtain ⟨D₀,cut⟩ := V.cut P.carrier (push i (V.env (tower V V.omega 3)))
    (fun z => ∃ w, V.mem w (z 2) ∧ RootValue V (z 0) (z 1) w)
    (by unfold RootValue LeastNode; sets16410)
  obtain ⟨p,mp,hit⟩ := g₀.meets (d:=D₀) (by
    intro q cq
    let j : Iℕ V := ⟨i,mi⟩
    obtain ⟨z,U,r,k,zq,cz,tree,_,nd,le,_⟩ :=
      high_refinement std sc cq (j+1) 0 ProductSpace.N.one_pos
    have mk : V.mem i k := le _ (ProductSpace.N.lt.mp (plus_incr j ProductSpace.N.one_pos))
    have r' := (node_map sc nd).2 _ mk
    exact ⟨z,(cut _).mpr ⟨(P.valid _).mpr cz,_,r'.1,(root_value tree).mpr r'.2⟩,cz,cq,zq⟩)
  exact ⟨p,mp,((cut _).mp hit).2⟩

theorem root_coordinate (sc : Scale V.toSets Φ N)
    (g₀ : Generic (InternalTree.order V.toSets κ Φ N) G₀)
    (mq : q ∈ G₀) (tq : InternalTree.Tree V.toSets κ Φ N q U s)
    (mp : p ∈ G₀) (hit : RootValue V p i w) :
    V.Map w (arity V.toSets κ N i) V.two ∧ ∃ r, V.mem r U ∧ V.atPair r i w := by
  obtain ⟨T,t,tr,_,_⟩ := g₀.valid _ mp
  have edge := (root_value tr).mp hit
  obtain ⟨k,nt⟩ := labelled tr tr.2.1
  obtain ⟨z,mz,zp,zq⟩ := g₀.directed _ mp _ mq
  obtain ⟨B,r,tz,_,_⟩ := g₀.valid _ mz
  have mt := refined_domain tr tz zp.2.2 _ tz.2.1
  have mi := (pair_domain (node_map sc nt) edge).1
  exact ⟨by rw [← map_at (node_map sc nt) edge]; exact nt.2.2 _ mi,
    r,refined_domain tq tz zq.2.2 _ tz.2.1,(tr.2.2 _ mt).1 _ edge⟩

def GenericMatrix (V : ZFCModel.{0}) (G₀ : Set V.obj) (W : ZFCModel.{0})
    (ι : V.obj → W.obj) (F : W.obj) :=
  (∃ Y, W.Map F W.omega Y) ∧
    ∀ i, V.mem i V.omega → ∃ p ∈ G₀, ∃ w, RootValue V p i w ∧ W.app F (ι i) = ι w

end
end IU11121.Spectra.FreshRows

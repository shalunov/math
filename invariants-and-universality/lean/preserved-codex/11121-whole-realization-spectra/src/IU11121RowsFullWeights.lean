import IU11121RowsFullCells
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


theorem child_codes (std : StandardApp V) (prod : V.Product D V.one A)
    (read : ∀ w, V.mem w D → ∃ v, V.mem v B ∧ V.app v k = w)
    (set : V.Product B V.one S) : V.AtMost A S := by
  obtain ⟨r,hr⟩ := V.relate A S (V.env k)
    (fun z => ∃ v i, z 1 = V.ordered v i ∧ z 0 = V.ordered (V.app v (z 2)) i)
    (by solveTree11121 std)
  apply disjoint_codes hr
  · intro x mx
    obtain ⟨w,i,mw,mi,rfl⟩ := (prod _).mp mx
    obtain ⟨v,mv,e⟩ := read w mw
    exact ⟨_,(set _).mpr ⟨v,i,mv,mi,rfl⟩,v,i,rfl,by change V.ordered w i = V.ordered (V.app v k) i;rw [e]⟩
  rintro x z y _ _ _ ⟨v,i,ev,ex⟩ ⟨u,j,eu,ez⟩
  change y = V.ordered v i at ev
  change y = V.ordered u j at eu
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) (ev.symm.trans eu)
  exact (show x = V.ordered (V.app v k) i from ex).trans
    (show z = V.ordered (V.app v k) i from ez).symm

theorem full_local (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (allT : ∀ x, V.mem x T ↔ ∃ i, Node V.toSets κ N x i)
    (we : ∀ x, V.mem x T → V.app f x = V.one)
    (ms : V.mem s T) (nd : Node V.toSets κ N s k)
    (box : FunctionBox V (arity V.toSets κ N k) V.two P) (g : V.obj) :
    LocalBound V.toSets κ N T f s k g := by
  intro h _
  obtain ⟨D,hD⟩ := V.cut P (V.env h) (fun z => V.sub (z 1) (z 0)) (by sets16410)
  obtain ⟨B,hB⟩ := V.cut T (push N (push T (push s (push k (V.env h)))))
    (fun z => Child V.toSets κ (z 1) (z 2) (z 3) (z 4) (z 0) ∧
      V.sub (z 5) (V.app (z 0) (z 4))) (by solveTree11121 std)
  have mb (v) : V.mem v B ↔ Child V.toSets κ N T s k v ∧ V.sub h (V.app v k) := by
    rw [hB]
    exact ⟨And.right,fun a => ⟨a.1.1,a⟩⟩
  obtain ⟨A,prod⟩ := V.cartesian D V.one
  obtain ⟨S,set⟩ := V.cartesian B V.one
  refine ⟨D,S,?_,?_,A,?_,?_⟩
  · intro w
    rw [hD,box]
    rfl
  · intro z
    rw [set]
    constructor
    · rintro ⟨v,i,mv,mi,rfl⟩
      obtain ⟨ch,sub⟩ := (mb v).mp mv
      exact ⟨v,i,ch,sub,(we _ ch.1).symm ▸ mi,rfl⟩
    rintro ⟨v,i,ch,sub,mi,rfl⟩
    exact ⟨v,i,(mb v).mpr ⟨ch,sub⟩,(we _ ch.1) ▸ mi,rfl⟩
  · rw [we _ ms]
    exact prod
  apply child_codes (k:=k) std prod _ set
  intro w mw
  obtain ⟨mp,sub⟩ := (hD _).mp mw
  obtain ⟨v,ch,e⟩ := (every_word sc allT nd).mp ((box _).mp mp)
  exact ⟨v,(mb v).mpr ⟨ch,e.symm ▸ (show V.sub h w from sub)⟩,e⟩

end
end IU11121.Spectra.FreshRows

import IU11121RowsTapeGraph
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
variable {R : V.obj} {side : Bool}

def BitWalk (V : ZFCModel.{0}) (p t z s : V.obj) :=
  ∀ a i n g P y j b, V.atPair p a (V.ordered i (V.ordered n (V.ordered g P))) →
    V.sub a s → V.atPair s i y → V.atPair y j b → ¬V.atPair g j b →
      ∃ l, V.atPair t (V.ordered i j) l ∧ V.atPair z l b

def Reaches (V : ZFCModel.{0}) (p t z : V.obj) :=
  ∀ i, V.mem i V.omega → ∃ s, Dom V.toSets p s ∧ Dom V.toSets s i ∧ BitWalk V p t z s

def PickTrial (V : ZFCModel.{0}) (p f z n : V.obj) :=
  V.mem n V.omega ∧ Reaches V p (V.app f n) z ∧ ∀ m, V.mem m n → ¬Reaches V p (V.app f m) z

def ReadDigit (V : ZFCModel.{0}) (p f z a : V.obj) :=
  ∃ n s, PickTrial V p f z n ∧ Dom V.toSets p s ∧ V.mem a s ∧ BitWalk V p (V.app f n) z s

theorem bit_walk (mp : V.Map p T A) (mt : V.Map t J L)
    (mz : V.Map z L V.two) (mw : V.Map w J V.two) (row : RowView V J t z w) :
    BitWalk V p t z s ↔ MatchesTape V p T s w := by
  constructor
  · intro walk a i n g Q y ma sub c sy j b yj no
    have e := (mp.2 _ ma).2
    change V.app p a = V.ordered i (V.ordered n (V.ordered g Q)) at c
    rw [c] at e
    obtain ⟨l,lt,lz⟩ := walk _ _ _ _ _ _ _ _ e sub sy yj no
    have m := (pair_domain mt lt).1
    have eq := row _ m
    rw [map_at mt lt,map_at mz lz] at eq
    exact eq.symm ▸ (mw.2 _ m).2
  intro matchW a i n g Q y j b e sub sy yj no
  have m := (pair_domain mp e).1
  have atw := matchW _ _ _ _ _ _ m sub (map_at mp e) sy _ _ yj no
  have r := (pair_domain mw atw).1
  have eq := row _ r
  rw [map_at mw atw] at eq
  exact ⟨_,(mt.2 _ r).2,eq ▸ (mz.2 _ (mt.2 _ r).1).2⟩

theorem reaches_iff (mp : V.Map p T A) (mt : V.Map t J L)
    (mz : V.Map z L V.two) (mw : V.Map w J V.two) (row : RowView V J t z w) :
    Reaches V p t z ↔ RunsForever V p T w := by
  constructor
  · intro reach i mi
    obtain ⟨s,⟨_,m⟩,⟨y,sy⟩,h⟩ := reach _ mi
    exact ⟨s,y,(pair_domain mp m).1,sy,(bit_walk mp mt mz mw row).mp h⟩
  intro m i mi
  obtain ⟨s,y,ms,sy,h⟩ := m _ mi
  exact ⟨s,⟨_,(mp.2 _ ms).2⟩,⟨_,sy⟩,(bit_walk mp mt mz mw row).mpr h⟩

end
end IU11121.Spectra.FreshRows

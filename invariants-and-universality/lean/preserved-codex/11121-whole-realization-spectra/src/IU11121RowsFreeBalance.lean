import IU11121RowsFreeRow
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

def BelowRow (V : ZFCModel.{0}) (k w x : V.obj) :=
  ∀ i j y, V.mem i k → (V.atPair w (V.ordered i j) y ↔ V.atPair x (V.ordered i j) y)

def RowLocal (V : ZFCModel.{0}) (Y D k : V.obj) :=
  ∀ w x, V.mem w Y → V.mem x Y → BelowRow V k w x → (V.mem w D ↔ V.mem x D)

theorem free_balance (sp : Space V K Y) (fin : FiniteSet V K)
    (sub : V.sub D Y) (ctl : RowLocal V Y D k) (mk : V.mem k V.omega)
    (cover : ∀ j, V.mem j m → V.atPair K k j)
    (fm : FiniteSet V m) (all : Space V m F) (mask : Mask V.toSets m g)
    (my : V.Map y m V.two) (gy : V.sub g y)
    (read : ∀ w, V.mem w E ↔ V.mem w D ∧ FreeRow V k g y w) :
    number V E * number V F = number V D * internalExp 2 (number V g) := by
  obtain ⟨U,um,mg⟩ := mask
  obtain ⟨I,d⟩ := difference V.laws m U
  obtain ⟨J,pr⟩ := V.cartesian (V.singleton k) I
  obtain ⟨a,ma,ev⟩ := free_word my mg gy d pr
  have im : V.sub I m := fun _ t => ((d _).mp t).1
  have jk : V.sub J K := by
    intro z mz
    obtain ⟨u,v,mu,mv,rfl⟩ := (pr _).mp mz
    obtain rfl := (Forcing.singleton_iff V.laws _ _).mp mu
    exact cover _ (im _ mv)
  obtain ⟨L,df⟩ := difference V.laws K J
  have lk : V.sub L K := fun _ l => ((df _).mp l).1
  have aux (w) (mw : V.mem w Y) (i j b) (mi : V.mem i k)
      (p : V.atPair w (V.ordered i j) b) : V.atPair L i j := by
    refine (df _).mpr ⟨(pair_domain ((sp _).mp mw) p).1,?_⟩
    intro h
    have r := (product_entry pr i j).mp h
    obtain rfl := (Forcing.singleton_iff V.laws _ _).mp r.1
    exact lt_irrefl (number V i) (ProductSpace.N.lt.mpr (by rw [num_recover mk];exact mi))
  have control : Controls V Y D L := by
    intro w x mw mx eq
    apply ctl w x mw mx
    intro i j b mi
    exact ⟨fun p => (eq _ _ (aux _ mw _ _ _ mi p)).mp p,
      fun p => (eq _ _ (aux _ mx _ _ _ mi p)).mpr p⟩
  have cnt := free_volume sp fin sub lk (double_diff jk df) control ma
    (E:=E) (fun w => (read w).trans (and_congr Iff.rfl (ev w)))
  rw [prod_count (fin_single V k) (fin_sub fm im) pr,singleton_count,one_mul] at cnt
  rw [mask_volume all fm um mg d,← cnt]
  ring

end
end IU11121.Spectra.FreshRows

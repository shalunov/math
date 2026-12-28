import IU11121RowsFreeVolume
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

def FreeRow (V : ZFCModel.{0}) (k g y w : V.obj) :=
  ∀ j b, V.atPair y j b → ¬V.atPair g j b → V.atPair w (V.ordered k j) b

theorem freeRowD (V : ZFCModel.{0}) (k g y w : Nat) :
    V.D (fun s => FreeRow V (s k) (s g) (s y) (s w)) := by
  unfold FreeRow
  repeat' first | apply D.atPair | apply D.every | apply D.neg | apply D.imp |
    apply liftatPair | apply tOrdered | apply tIndex

theorem FreeRow.unique (my : V.Map y m V.two) (mx : V.Map x m V.two)
    (gy : V.sub g y) (gx : V.sub g x) (mw : V.Map w K V.two)
    (fy : FreeRow V k g y w) (fx : FreeRow V k g x w) : y = x := by
  apply V.map_ext my mx
  intro j mj
  by_cases hy : V.atPair g j (V.app y j)
  · exact (map_at mx (gx _ hy)).symm
  by_cases hx : V.atPair g j (V.app x j)
  · exact map_at my (gy _ hx)
  exact (map_at mw (fy _ _ (my.2 _ mj).2 hy)).symm.trans (map_at mw (fx _ _ (mx.2 _ mj).2 hx))

theorem free_word (my : V.Map y m V.two) (mg : V.Map g U V.two)
    (gy : V.sub g y) (diff : Diff V.toSets m U I) (pr : V.Product (V.singleton k) I J) :
    ∃ a, V.Map a J V.two ∧ ∀ w, FreeRow V k g y w ↔ V.sub a w := by
  obtain ⟨r,h⟩ := V.relate J V.two (push k (V.env y))
    (fun z => ∃ j, z 0 = V.ordered (z 2) j ∧ V.atPair (z 3) j (z 1)) (by sets16410)
  change V.Rel J V.two r (fun i b => ∃ j, i = V.ordered k j ∧ V.atPair y j b) at h
  obtain ⟨a,ma,ev⟩ := select h (by
    intro i mi
    obtain ⟨u,j,mu,mj,rfl⟩ := (pr _).mp mi
    obtain rfl := (Forcing.singleton_iff V.laws _ _).mp mu
    obtain ⟨s,t⟩ := my.2 j ((diff _).mp mj).1
    exact ⟨_,s,j,rfl,t⟩)
  refine ⟨a,ma,?_⟩
  intro w
  constructor
  · intro f z mz
    obtain ⟨i,mi,rfl⟩ := ma.1 _ mz
    obtain ⟨j,e,b⟩ := ev i mi
    subst i
    have mj := (product_entry pr k j).mp mi
    exact f _ _ b (fun t => ((diff _).mp mj.2).2 (pair_domain mg t).1)
  intro sub j b yb no
  have mj : V.mem j I := (diff _).mpr ⟨(pair_domain my yb).1,by
    intro ju
    have gj := (mg.2 _ ju).2
    have e := (map_at my (gy _ gj)).symm.trans (map_at my yb)
    exact no (e ▸ gj)⟩
  have mi := (product_entry pr k j).mpr ⟨(Forcing.singleton_iff V.laws _ _).mpr rfl,mj⟩
  obtain ⟨i,e,q⟩ := ev _ mi
  obtain rfl := (ordered_inj (M:=V) e).2
  have eq := (map_at my q).symm.trans (map_at my yb)
  exact eq ▸ sub _ (ma.2 _ mi).2

end
end IU11121.Spectra.FreshRows

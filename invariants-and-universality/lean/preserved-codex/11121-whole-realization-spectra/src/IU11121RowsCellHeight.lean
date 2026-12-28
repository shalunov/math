import IU11121RowsCofinalSubset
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

def CellShape (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N s k z : V.obj) :=
  Node V.toSets κ N s k ∧ ∃ n g P, Creature V.toSets κ Φ N k n g P ∧
    z = V.ordered k (V.ordered n (V.ordered g P))

theorem label_height (tr : V.isTrans H)
    (cr : Creature V.toSets κ Φ N k n g P) (mk : V.mem k H) (mn : V.mem n H)
    (ar : V.sub (arity V.toSets κ N k) H) (ba : V.sub V.two H) :
    V.mem (V.ordered k (V.ordered n (V.ordered g P))) (tower V H 10) := by
  have hp : V.mem P (tower V H 4) := by
    apply (V.laws.power_spec _ _).mpr
    intro w mw
    have me := (cr.2.2.2.2.1 _ mw).1
    exact map_level (n:=0) me ar fun _ m => ba _ (me.2 _ m).1
  obtain ⟨u,um,mg⟩ := cr.2.2.1
  have hg := map_level (H:=H) (n:=0) mg (join_sub (V:=V) um ar)
    (fun _ m => ba _ (mg.2 _ m).1)
  exact paired (V:=V) (n:=8) (tower_mono tr (by decide : 0 ≤ 8) _ mk)
    (paired (V:=V) (n:=6) (tower_mono tr (by decide : 0 ≤ 6) _ mn)
      (paired (V:=V) (n:=4) (tower_mono tr (by decide : 3 ≤ 4) _ hg) hp))

theorem label_global (sc : Scale V.toSets Φ N) (sh : CellShape V κ Φ N s k z) :
    V.mem z (tower V V.omega 10) := by
  obtain ⟨nd,n,g,P,cr,rfl⟩ := sh
  exact label_height V.omega_ord.1 cr nd.1 cr.1
    (V.omega_ord.1 _ (arity_number sc κ nd.1))
    (V.omega_ord.1 _ (V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)))

theorem label_finite (sc : Scale V.toSets Φ N) (L : Iℕ V) :
    ∃ A, FiniteSet V A ∧ ∀ (d : Measured.Kind) s k z,
      CellShape V d Φ N s k z → V.mem k L.val → V.mem z A := by
  obtain ⟨f,mf,ev⟩ := restrict_map sc.2.1 (V.omega_ord.1 _ L.num)
  obtain ⟨j,bj⟩ := numeric_image_bound L.finite mf
  let a : Iℕ V := L+j+2
  have tr := (ord_mem V.omega_ord a.num).1
  have la : L ≤ a := (le_add_of_nonneg_right (ProductSpace.N.nonneg j)).trans
    (le_add_of_nonneg_right (two_positive V).le)
  have ja : j ≤ a := (le_add_of_nonneg_left (ProductSpace.N.nonneg L)).trans
    (le_add_of_nonneg_right (two_positive V).le)
  have ta : (2:Iℕ V) ≤ a := le_add_of_nonneg_left (ProductSpace.N.nonneg _)
  have ba : V.sub V.two a.val := by rw [← model_two];exact ta
  refine ⟨tower V a.val 10,finite_tower a.finite 10,?_⟩
  rintro d s k z ⟨nd,n,g,P,cr,rfl⟩ mk
  let i : Iℕ V := ⟨n,cr.1⟩
  let j' : Iℕ V := ⟨k,nd.1⟩
  have na : V.mem n a.val := ProductSpace.N.lt.mp
    (lt_of_le_of_lt (show i ≤ j' from cr.2.1)
      ((show j' < L from ProductSpace.N.lt.mpr mk).trans_le la))
  refine label_height tr cr (ProductSpace.N.sub.mp la _ mk) na ?_ ba
  cases d with
  | random => exact tr _ (ba _ ((two_iff V.laws _).mpr (.inr rfl)))
  | star =>
    have h := bj _ mk
    rw [ev _ mk] at h
    exact tr _ (ProductSpace.N.sub.mp ja _ h)

end
end IU11121.Spectra.FreshRows

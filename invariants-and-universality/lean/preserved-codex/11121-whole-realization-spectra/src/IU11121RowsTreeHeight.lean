import IU11121RowsFiniteHeight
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

theorem node_height_bound (sc : Scale V.toSets Φ N) (l : Iℕ V) :
    ∃ H, FiniteSet V H ∧ ∀ (κ : Measured.Kind) s k,
      Node V.toSets κ N s k → V.mem k l.val → V.mem s H := by
  obtain ⟨f,mf,ev⟩ := restrict_map sc.2.1 (V.omega_ord.1 _ l.num)
  obtain ⟨j,bj⟩ := numeric_image_bound l.finite mf
  let a : Iℕ V := l+j+2
  have tr := (ord_mem V.omega_ord a.num).1
  have la : l ≤ a := (le_add_of_nonneg_right (ProductSpace.N.nonneg j)).trans
    (le_add_of_nonneg_right (two_positive V).le)
  have ja : j ≤ a := (le_add_of_nonneg_left (ProductSpace.N.nonneg l)).trans
    (le_add_of_nonneg_right (two_positive V).le)
  have ta : (2:Iℕ V) ≤ a := le_add_of_nonneg_left (ProductSpace.N.nonneg _)
  have ba : V.sub V.two a.val := by rw [← model_two];exact ta
  refine ⟨tower V a.val 6,finite_tower a.finite 6,?_⟩
  intro d s k nd mk
  have kl := (ord_mem V.omega_ord l.num).1 _ mk
  have ka := join_sub (V:=V) kl (ProductSpace.N.sub.mp la)
  apply map_level (n:=3) (node_map sc nd) (join_sub (V:=V) ka (tower_mono tr (by decide : 0 ≤ 3)))
  intro i mi
  have ar : V.sub (arity V.toSets d N i) a.val := by
    cases d with
    | random =>
      exact tr _ (ba _ ((two_iff V.laws _).mpr (.inr rfl)))
    | star =>
      have h := bj _ (kl _ mi)
      rw [ev _ (kl _ mi)] at h
      exact tr _ (ProductSpace.N.sub.mp ja _ h)
  have w := nd.2.2 _ mi
  exact map_level (n:=0) w ar (fun _ m => ba _ (w.2 _ m).1)

theorem finite_truncation (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (κ : Measured.Kind) (T : V.obj) (l : Iℕ V) :
    ∃ A, FiniteSet V A ∧ ∀ s, V.mem s A ↔ V.mem s T ∧
      ∃ k, Node V.toSets κ N s k ∧ V.mem k l.val := by
  obtain ⟨H,fh,all⟩ := node_height_bound sc l
  obtain ⟨A,rd⟩ := V.cut T (push N (V.env l.val))
    (fun z => ∃ k, Node V.toSets κ (z 1) (z 0) k ∧ V.mem k (z 2)) (by solveTree11121 std)
  refine ⟨A,fin_sub fh ?_,rd⟩
  intro s ms
  obtain ⟨k,nd,mk⟩ := ((rd _).mp ms).2
  exact all κ s k nd mk

end
end IU11121.Spectra.FreshRows

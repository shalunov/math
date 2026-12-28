import IU11121RowsExclusion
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


def SplitRecipe (V : ZFCModel.{0}) (a A E u : V.obj) :=
  ∃ z, z = V.ordered A E ∧ a = V.ordered z u

def Permitted (V : ZFCModel.{0}) (ω j β E u : V.obj) :=
  ∀ n y, V.mem n ω → V.atPair u n y →
    (V.mem n E → V.mem y j) ∧ ∃ r t, V.mem r β ∧ V.mem t ω ∧ y = V.ordered r t

def Recipes (V : ZFCModel.{0}) (j k B β a : V.obj) :=
  ∃ A E u, SplitRecipe V a A E u ∧ V.mem A (V.power B) ∧ V.mem E (V.power V.omega) ∧
    V.Map u V.omega k ∧ Permitted V V.omega j β E u

theorem split_unique {a₀ b₀ c₀ : V.obj} (one : SplitRecipe V a A E u)
    (two : SplitRecipe V a a₀ b₀ c₀) : A = a₀ ∧ E = b₀ ∧ u = c₀ := by
  obtain ⟨_,rfl,h⟩ := one
  obtain ⟨_,rfl,s⟩ := two
  obtain ⟨e,v⟩ := ordered_inj (M := V) (h.symm.trans s)
  exact ⟨(ordered_inj (M := V) e).1,(ordered_inj (M := V) e).2,v⟩

theorem recipe_family (V : ZFCModel.{0}) (j k B t : V.obj) :
    ∃ C D, V.Map C t D ∧ ∀ β, V.mem β t → ∀ a, V.mem a (V.app C β) ↔ Recipes V j k B β a := by
  obtain ⟨J,hJ⟩ := V.cartesian (V.power B) (V.power V.omega)
  obtain ⟨F,hF⟩ := V.map_space V.omega k
  obtain ⟨K,hK⟩ := V.cartesian J F
  have sub (β a) (r : Recipes V j k B β a) : V.mem a K := by
    obtain ⟨_,_,_,⟨_,rfl,rfl⟩,m,n,t,_⟩ := r
    exact (prod_mem (V := V) hK).mpr ⟨(prod_mem (V := V) hJ).mpr ⟨m,n⟩,(hF _).mpr t⟩
  obtain ⟨r,hr⟩ := V.relate t (V.power K)
    (push (V.power B) (push (V.power V.omega) (push F (push V.omega (V.env j)))))
    (fun s => ∀ a, V.mem a (s 1) ↔ ∃ A E u, SplitRecipe V a A E u ∧ V.mem A (s 2) ∧
      V.mem E (s 3) ∧ V.mem u (s 4) ∧ Permitted V (s 5) (s 6) (s 0) E u)
    (by unfold SplitRecipe Permitted; sets16410)
  obtain ⟨C,mC,ev⟩ := select hr (by
    intro β _
    obtain ⟨d,hd⟩ := V.cut K
      (push (V.power B) (push (V.power V.omega) (push F (push V.omega (push j (V.env β))))))
      (fun s => ∃ A E u, SplitRecipe V (s 0) A E u ∧ V.mem A (s 1) ∧ V.mem E (s 2) ∧
        V.mem u (s 3) ∧ Permitted V (s 4) (s 5) (s 6) E u) (by unfold SplitRecipe Permitted; sets16410)
    refine ⟨d,(V.laws.power_spec _ _).mpr (fun _ m => ((hd _).mp m).1),?_⟩
    intro a
    apply (hd _).trans
    apply and_iff_right_of_imp
    rintro ⟨A,E,u,sp,mA,mE,mu,ok⟩
    exact sub β _ ⟨A,E,u,sp,mA,mE,(hF _).mp mu,ok⟩)
  refine ⟨C,_,mC,?_⟩
  intro β mβ a
  exact (ev _ mβ a).trans (exists_congr fun _ => exists_congr fun _ => exists_congr fun u =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr (hF u) Iff.rfl))))

theorem recipe_bound {β : V.obj} (gch : V.GCH) (sm : V.AtMost B V.omega)
    (mb : V.mem β V.omegaTwo) (ok : ∀ a, V.mem a X → Recipes V j k B β a) :
    V.AtMost X V.omegaOne := by
  have cw := next_inf (V := V) ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec
  have ch := (gch_powers gch).1
  have small := small_of_equinum ch
  obtain ⟨J,hJ⟩ := V.cartesian (V.power B) (V.power V.omega)
  obtain ⟨Y,hY⟩ := V.cartesian β V.omega
  obtain ⟨F,hF⟩ := V.map_space V.omega Y
  obtain ⟨K,hK⟩ := V.cartesian J F
  have smY := prod_size cw hY (below_next V.laws.omegaTwo_spec cw mb) (small_omega cw)
  have smF := countable_power (V := V) ⟨V.omega_card,.inl rfl⟩ ch smY hF
  apply ZFCModel.trans (M := V) _ (prod_size cw hK
    (prod_size cw hJ (ZFCModel.trans (power_mono sm) small) small) smF)
  apply sub_bound
  intro a ma
  obtain ⟨A,E,u,⟨_,rfl,rfl⟩,mA,mE,mu,perm⟩ := ok a ma
  apply (prod_mem (V := V) hK).mpr
  refine ⟨(prod_mem (V := V) hJ).mpr ⟨mA,mE⟩,(hF _).mpr ⟨mu.1,?_⟩⟩
  exact fun n mn => ⟨(hY _).mpr (perm n _ mn (mu.2 _ mn).2).2,(mu.2 _ mn).2⟩

end
end IU11121.Spectra.FreshRows

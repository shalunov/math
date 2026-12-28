import IU11121RowsUncountable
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


def WideClosure (V : ZFCModel.{0}) (f d : V.obj) :=
  V.mem V.omega d ∧ ∀ u, V.Map u V.omega d →
    ∃ a, V.mem a d ∧ V.mem (V.app f a) d ∧ ∀ n, V.mem n V.omega → V.mem (V.app u n) a

theorem wide_closure (mf : V.Map f V.omegaTwo V.omegaTwo) :
    ∃ d, V.mem d V.omegaTwo ∧ WideClosure V f d := by
  have c0 : V.InfiniteCard V.omega := ⟨V.omega_card,.inl rfl⟩
  have n1 := V.laws.omegaOne_spec
  have n2 := V.laws.omegaTwo_spec
  have c1 := next_inf c0 n1
  obtain ⟨g,mg,above,up⟩ := rising_sequence c1 n2 mf
  obtain ⟨z,mz,bz⟩ := bounded_next c1 n2 (V.refl_bound _) mg
  obtain ⟨S,hS⟩ := V.cut V.omegaTwo (push V.omegaOne (V.env g))
    (fun s => ∀ i a, V.mem i (s 1) → V.atPair (s 2) i a → V.mem a (s 0)) (by sets16410)
  have read (p) : V.mem p S ↔ V.mem p V.omegaTwo ∧
      ∀ i, V.mem i V.omegaOne → V.mem (V.app g i) p :=
    (hS p).trans (and_congr Iff.rfl ⟨fun e _ m => e _ _ m (mg.2 _ m).2,
      fun e i _ mi h => map_at mg h ▸ e i mi⟩)
  obtain ⟨d,ds,first⟩ := V.laws.foundation S (nonempty_set ((read _).mpr ⟨mz,bz⟩))
  obtain ⟨md,gap⟩ := (read _).mp ds
  have od := ord_mem n2.1.1 md
  have cover (p) (mp : V.mem p d) : ∃ i, V.mem i V.omegaOne ∧ V.mem p (V.app g i) := by
    by_contra no
    apply first p mp
    apply (read _).mpr
    refine ⟨n2.1.1.1 _ md _ mp,?_⟩
    intro i mi
    rcases od.2.2 _ _ (gap _ mi) mp with e|h|h
    · obtain ⟨j,mj,ij⟩ := larger c1 mi
      exact (no ⟨j,mj,e ▸ (up _ _ mi mj ij).1⟩).elim
    · exact h
    exact (no ⟨i,mi,h⟩).elim
  refine ⟨d,md,od.1 _ (gap _ n1.2.1) _ ((ord_mem n2.1.1 (mg.2 _ n1.2.1).1).1 _
    (above _ n1.2.1) _ n1.2.1),?_⟩
  intro u mu
  obtain ⟨r,hr⟩ := V.relate V.omega V.omegaOne (push u (V.env g))
    (fun s => ∃ a b, V.atPair (s 2) (s 0) a ∧ V.atPair (s 3) (s 1) b ∧ V.mem a b)
    (by sets16410)
  obtain ⟨v,mv,ev⟩ := select hr (by
    intro n mn
    obtain ⟨i,mi,hit⟩ := cover _ (mu.2 _ mn).1
    exact ⟨i,mi,_,_,(mu.2 _ mn).2,(mg.2 _ mi).2,hit⟩)
  obtain ⟨i,mi,bd⟩ := bounded_next c0 n1 (V.refl_bound _) mv
  obtain ⟨j,mj,ij⟩ := larger c1 mi
  refine ⟨_,gap _ mi,od.1 _ (gap _ mj) _ (up _ _ mi mj ij).2,?_⟩
  intro n mn
  obtain ⟨a,b,ea,eb,ab⟩ := ev _ mn
  have e : V.mem (V.app u n) (V.app g (V.app v n)) := by
    change V.atPair u n a at ea
    change V.atPair g (V.app v n) b at eb
    rwa [map_at mu ea,map_at mg eb]
  exact (ord_mem n2.1.1 (mg.2 _ mi).1).1 _ (up _ _ (mv.2 _ mn).1 mi (bd _ mn)).1 _ e

end
end IU11121.Spectra.FreshRows

import IU11121RowsTapTruth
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


variable {i₁ b₁ μ₁ p₁ d₁ ρ₁ U' s₁ F₁ c₁ f₁ g₁ l₁ b₀ X' Y' : W.obj} {c₀ f₀ : V.obj}
variable (R : RandomOver V W V.omegaTwo)

theorem hit_outside (rich : RichPair R i₁ b₁ μ₁ p₁ d₁ ρ₁ X' Y')
    (ms : W.mem s₁ b₁) (pos : W.app μ₁ s₁ ≠ W.empty) (md : V.mem d V.omegaTwo) :
    ∃ m, V.mem m V.omegaTwo ∧ ¬ V.mem m d ∧ W.mem (W.app X' (R.old m)) s₁ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,marg,_⟩ := rich.1.2.2.2.2
  obtain ⟨a,box,eq⟩ := marg s₁ ms
  have ma := rich.1.2.1.2.2.1 _ ⟨_,_,ms,rich.1.1.2.1.1.2.1,box⟩
  obtain ⟨l,sl,sm,_,hit⟩ := (rich.2.2.2.2 a ma).1
  have nw := V.laws.omegaTwo_spec
  have cw := next_inf (V := V) ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec
  have sm' := ZFCModel.trans sm (small_omega cw)
  obtain ⟨u,su,mu,lu,du⟩ := double_bound cw sl (nw.1.1.1 _ md) sm' (below_next nw cw md)
  obtain ⟨J,sj,_,big,out⟩ := whole_free_block cw (smaller nw.1 nw.2.1) sm' su mu
  obtain ⟨m,mm,read⟩ := hit (by rwa [eq]) J ⟨big,sj,fun m h ml => (out m h).1 (lu _ ml)⟩
  exact ⟨m,sj _ mm,fun h => (out _ mm).1 (du _ h),((prod_mem box).mp read).1⟩

theorem align_first (out : Outcome R U' l V.empty i₁ l₁ X')
    (mm : V.mem m V.omegaTwo) (col : Col V h j l m) (sq : ProdSet V.toSets V.two V.omega j)
    (fixed : ∀ n, V.mem n V.omega → V.app q (V.ordered V.empty n) = V.app h (V.ordered V.empty n))
    (ax : AxisStream R U' q V.empty x₁) :
    W.app X' (R.old m) = W.app l₁ x₁ := by
  obtain ⟨_,_,t,tr,ev⟩ := out
  have m' := (lift_mem R _ _).mpr mm
  rw [ev _ m']
  apply congrArg (W.app l₁)
  apply W.map_ext (tr.2.2.1 _ m').1 ax.1.1
  intro r mr
  obtain ⟨n,mn,rfl⟩ := (R.membership V.omega r).mp ((lift_omega R).symm ▸ mr)
  rw [tr.2.2.2 _ _ mm mn,ax.2 _ mn,fixed _ mn,col _ ((prod_mem sq).mpr
    ⟨(two_iff V.laws _).mpr (.inl rfl),mn⟩)]

end
end IU11121.Spectra.FreshRows

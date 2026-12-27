import IU11121RecursiveCompare
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {a₁ i₁ t₁ A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
         {a₂ i₂ t₂ A₂ B₂ C₂ x₂ y₂ v₂ : W'.obj}
variable {z₁ : W.obj} {z₂ : W'.obj}
variable {b₁ μ₁ p₁ d₁ ρ₁ r₁ T₁ U₁ s₁ f₁ e₁ : W.obj}
         {b₂ μ₂ p₂ d₂ ρ₂ r₂ T₂ s₂ f₂ e₂ : W'.obj}

theorem root_mass (sp : Subproduct R R' p) (cs : CodeSupport R')
    (sq : ProdSet V.toSets V.omega V.omega Q)
    (eq : Identical R R' Q U A₁ B₁ C₁ A₂ B₂ C₂)
    (ev : Evaluation W i₁ b₁ μ₁ p₁ d₁ ρ₁ A₁ B₁ C₁ r₁)
    (ev' : Evaluation W' i₂ b₂ μ₂ p₂ d₂ ρ₂ A₂ B₂ C₂ r₂)
    (hn : V.mem n V.omega)
    (row : W.atPair r₁ (R.old n) a₁) (row' : W'.atPair r₂ (R'.old n) a₂) :
    Matches R R' Q (W.app ρ₁ a₁) (W'.app ρ₂ a₂) := by
  obtain ⟨L,list,sm⟩ := lists V
  obtain ⟨J,hJ⟩ := V.cartesian L L
  obtain ⟨K,hK⟩ := V.cartesian J Q
  have qm := V.omega_square sq
  have jm := ZFCModel.trans (M := V) (product_bound hJ sq sm sm) qm
  have km := ZFCModel.trans (M := V) (product_bound hK sq jm qm) qm
  have zero := V.laws.infinity.1.1
  have pair := (prod_mem sq).mpr ⟨zero,zero⟩
  have ne := (prod_mem (V := V) hK).mpr ⟨(prod_mem (V := V) hJ).mpr ⟨list.empty,list.empty⟩,pair⟩
  have h := lift_set_product R sq
  have h' := lift_set_product R' sq
  rw [lift_omega] at h h'
  obtain ⟨T,_,rc⟩ := record ev h (list.lift R) (lift_set_product R hJ) (lift_set_product R hK)
  obtain ⟨T',sub,rc'⟩ := record ev' h' (list.lift R') (lift_set_product R' hJ)
    (lift_set_product R' hK)
  obtain ⟨_,m⟩ := sp.raise cs km ⟨_,ne⟩ sub
  exact compare_root sp cs sq list hK eq ev ev' rc rc' m hn row row'

theorem evaluation (law : Law V i b μ p d ρ) (sq : ProdSet V.toSets V.omega V.omega Q)
    (prog : Program V i Q U A B C) (hn : V.mem n V.omega)
    (ha : V.mem a d) (dec : Decodes V i A B C n a) :
    ∃ r, Evaluation V i b μ p d ρ A B C r ∧ V.atPair r n a := by
  obtain ⟨r,sol⟩ := solve law.1.1 law.2.1 sq prog
  have ev : Evaluation V i b μ p d ρ A B C r :=
    ⟨law,sol,prog.2.2.2.1,prog.2.2.2.2.1,
      fun _ _ e => ((prod_mem sq).mp (prog.2.2.1 _ e)).2,prog.2.2.2.2.2⟩
  obtain ⟨u,hu,row,read⟩ := sol.root sq prog.2.2.1 hn
  have sub := fun z h => (V.laws.power_spec _ _).mp (law.2.1.2.1.1 z h)
  obtain rfl := exact_read ev.rank law.2.1.1 (sub a ha) (sub u hu) dec read
  exact ⟨r,ev,row⟩

end
end IU11121.Spectra.Recursive

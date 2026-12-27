import IU11121RecursivePlanar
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

theorem plane_mass (sp : Subproduct R R' p) (cs : CodeSupport R')
    (sq : ProdSet V.toSets V.omega V.omega Q)
    (eq : Identical R R' Q U A₁ B₁ C₁ A₂ B₂ C₂)
    (law : Law W i₁ b₁ μ₁ p₁ d₁ ρ₁) (law' : Law W' i₂ b₂ μ₂ p₂ d₂ ρ₂)
    (prog : Program W i₁ (R.old Q) (R.old U) A₁ B₁ C₁)
    (prog' : Program W' i₂ (R'.old Q) (R'.old U) A₂ B₂ C₂)
    (hn : V.mem n V.omega) (ha : W.mem a₁ d₁) (ha' : W'.mem a₂ d₂)
    (dec : Decodes W i₁ A₁ B₁ C₁ (R.old n) a₁)
    (dec' : Decodes W' i₂ A₂ B₂ C₂ (R'.old n) a₂) :
    Matches R R' Q (W.app ρ₁ a₁) (W'.app ρ₂ a₂) := by
  have h := lift_set_product R sq
  have h' := lift_set_product R' sq
  rw [lift_omega] at h h'
  obtain ⟨_,ev,row⟩ := evaluation law h prog ((old_num R _).mpr hn) ha dec
  obtain ⟨_,ev',row'⟩ := evaluation law' h' prog' ((old_num R' _).mpr hn) ha' dec'
  exact root_mass sp cs sq eq ev ev' hn row row'

theorem null_forward (mt : Matches R R' Q x₁ x₂) (h : x₁ = W.empty) : x₂ = W'.empty := by
  apply W'.laws.ext
  intro z
  refine iff_of_false ?_ (W'.laws.empty_spec _)
  intro m
  obtain ⟨_,_,l⟩ := mt.symm.move m
  exact W.laws.empty_spec _ (h ▸ l)

theorem null_iff (mt : Matches R R' Q x₁ x₂) : x₁ = W.empty ↔ x₂ = W'.empty :=
  ⟨null_forward mt,null_forward mt.symm⟩

/-- Delete edges to nodes forced false by the chosen first coordinate.
If the root itself is forced false its entire section is empty. -/
def Pruned (V : ZFCModel.{0}) (A C x D : V.obj) :=
  ∀ n m, V.atPair D n m ↔ V.atPair C n m ∧ ¬ Below V A m x

theorem prune (sq : ProdSet V.toSets V.omega V.omega Q)
    (prog : Program V i Q U A B C) (x : V.obj) :
    ∃ D, Pruned V A C x D ∧ Program V i Q U V.empty B D := by
  obtain ⟨D,hD⟩ := V.relate V.omega V.omega (push C (push A (V.env x)))
    (fun z => V.atPair (z 2) (z 0) (z 1) ∧ ¬ Below V (z 3) (z 1) (z 4))
    (by unfold Below; sets16410)
  have rule : Pruned V A C x D := by
    intro n m
    refine (rel_all hD _ _).trans ⟨fun h => h.2.2,fun h => ?_⟩
    have b := (prod_mem sq).mp (prog.2.2.1 _ h.1)
    exact ⟨b.1,b.2,h⟩
  refine ⟨D,rule,fun _ h => (V.laws.empty_spec _ h).elim,prog.2.1,
    fun _ m => (sq _).mpr (hD.1 _ m),?_,prog.2.2.2.2.1,?_⟩
  · exact fun _ _ => ⟨_,.inl rfl,fun _ =>
      iff_of_false (V.laws.empty_spec _) (V.laws.empty_spec _)⟩
  intro H sub hit
  obtain ⟨n,hn,low⟩ := prog.2.2.2.2.2 H sub hit
  exact ⟨_,hn,fun m e => low m ((rule _ _).mp e).1⟩

end
end IU11121.Spectra.Recursive

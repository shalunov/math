import IU11121RecursiveAssignment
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

theorem preimage_small (mf : V.Map f i k) (inj : V.InjOn f i) (small : V.AtMost E V.omega) :
    ∃ h, V.sub h i ∧ V.AtMost h V.omega ∧ ∀ x, V.mem x i →
      (V.mem x h ↔ V.mem (V.app f x) E) := by
  obtain ⟨h,hh⟩ := V.cut i (push f (V.env E))
    (fun z => ∃ y, V.atPair (z 1) (z 0) y ∧ V.mem y (z 2)) (by sets16410)
  have sub : V.sub h i := fun _ m => ((hh _).mp m).1
  have read (x) (m : V.mem x i) : V.mem x h ↔ V.mem (V.app f x) E := by
    refine (hh _).trans ⟨fun ⟨_,_,e,l⟩ => (map_at mf e).symm ▸ l,
      fun l => ⟨m,_,(mf.2 _ m).2,l⟩⟩
  obtain ⟨T,hT⟩ := V.relate h E (V.env f) (fun z => V.atPair (z 2) (z 0) (z 1)) (by sets16410)
  refine ⟨h,sub,ZFCModel.trans (disjoint_codes hT ?_ ?_) small,read⟩
  · intro x m
    exact ⟨_,(read _ (sub _ m)).mp m,(mf.2 _ (sub _ m)).2⟩
  intro x y z mx my _ ex ey
  exact inj _ _ (sub _ mx) (sub _ my) ((map_at mf ex).trans (map_at mf ey).symm)

/-- The exceptional set is formed in the full extension, for an arbitrary
injection. Away from it, the exact restriction for the point and event
omits its assigned index whenever that index avoids the point support. -/
def Exceptional {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (i b μ p d ρ F : W.obj) :=
  ∀ a, W.mem a d →
    ∃ Q U n A B C s E f g w,
      ProdSet V.toSets V.omega V.omega Q ∧ ProdSet V.toSets V.omega Q U ∧ V.mem n V.omega ∧
      Program W i (R.old Q) (R.old U) A B C ∧ Decodes W i A B C (R.old n) a ∧
      Supported R s Q U A B C ∧ Rows V k s E ∧ Weights W i b μ p d ρ a f g w ∧
      ∀ α, W.Map α i (R.old k) → W.InjOn α i →
        ∃ h, W.sub h i ∧ W.AtMost h W.omega ∧
          (∀ x, W.mem x i → (W.mem x h ↔ W.mem (W.app α x) (R.old E))) ∧
          ∀ x, W.mem x i → ¬ W.mem x h → ¬ W.mem (W.app α x) (W.app F x) →
            ∃ j X, V.mem j k ∧ R.old j = W.app α x ∧ R.old X = W.app F x ∧
              ¬ V.mem j E ∧ ¬ V.mem j X ∧ JointRead R Q U n E X i μ a A B C x g w

theorem exceptional (sep : SeparateRows R) (lawW : Law W i₁ b₁ μ₁ p₁ d₁ ρ₁)
    (assigned : Assigned R i₁ f₁) : Exceptional R i₁ b₁ μ₁ p₁ d₁ ρ₁ f₁ := by
  intro a ha
  obtain ⟨Q,U,n,A,B,C,s,E,f,g,w,sq,cube,mn,pg,dec,h,e,wt,read⟩ :=
    sep.2 _ _ _ _ _ _ _ lawW ha
  refine ⟨Q,U,n,A,B,C,s,E,f,g,w,sq,cube,mn,pg,dec,h,e,wt,?_⟩
  intro α mα inj
  obtain ⟨z,zi,zm,eq⟩ := preimage_small mα inj (lift_small R e.2.1)
  refine ⟨z,zi,zm,eq,?_⟩
  intro x hx out avoid
  obtain ⟨j,mj,ej⟩ := (R.membership _ _).mp (mα.2 _ hx).1
  obtain ⟨_,_,X,ex,rx⟩ := assigned.2 _ hx
  have miss := mt (eq _ hx).mpr out
  rw [← ej] at miss avoid
  rw [← ex] at avoid
  exact ⟨j,X,mj,ej,ex,mt (lift_mem R _ _).mpr miss,mt (lift_mem R _ _).mpr avoid,
    read x X hx rx⟩

end
end IU11121.Spectra.Recursive

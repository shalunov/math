import IU11121RecursiveLaw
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

def Supported {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k) (s Q U : V.obj)
    (A B C : W.obj) :=
  V.sub s R.bits ∧ V.AtMost s V.omega ∧ IU11122.ListedRows V k s ∧
    OnBits R s U A ∧ OnBits R s U B ∧ OnBits R s Q C

theorem support (all : CodeSupport R)
    (sq : ProdSet V.toSets V.omega V.omega Q) (cube : ProdSet V.toSets V.omega Q U)
    (prog : Program W i₁ (R.old Q) (R.old U) A₁ B₁ C₁) :
    ∃ s, Supported R s Q U A₁ B₁ C₁ := by
  have qm := V.omega_square sq
  have um := ZFCModel.trans (M := V) (product_bound cube sq (V.refl_bound _) qm) qm
  have zero := V.laws.infinity.1.1
  have pair := (prod_mem sq).mpr ⟨zero,zero⟩
  have tn := (prod_mem cube).mpr ⟨zero,pair⟩
  obtain ⟨x,hx,mx,ax⟩ := all _ um ⟨_,tn⟩ _ prog.1
  obtain ⟨y,hy,my,xy,by'⟩ := support_step all um ⟨_,tn⟩ prog.2.1 hx mx
  obtain ⟨s,hs,ms,ys,cs⟩ := support_step all qm ⟨_,pair⟩ prog.2.2.1 hy my
  exact ⟨s,hs,ms,IU11122.list_rows R.product.1 hs ms,(ax.widen xy).widen ys,by'.widen ys,cs⟩

theorem Supported.lower (h : Supported R s Q U A₁ B₁ C₁)
    (sp : Subproduct R R' p) (ss : V.sub s R'.bits) :
    ∃ A B C, Identical R R' Q U A₁ B₁ C₁ A B C := by
  obtain ⟨_,_,_,ha,hb,hc⟩ := h
  have ar := algebra_of_random R
  have ar' := algebra_of_random R'
  obtain ⟨A,mA⟩ := sp.lower ar ar' ss ha
  obtain ⟨B,mB⟩ := sp.lower ar ar' ss hb
  obtain ⟨C,mC⟩ := sp.lower ar ar' ss hc
  exact ⟨A,B,C,mA,mB,mC⟩

def Output {V W W' : ZFCModel.{0}} {k l : V.obj}
    (R : RandomOver V W k) (S : RandomOver V W' l) (Q U n : V.obj)
    (i a A B C : W.obj) (I b μ p d ρ : W'.obj) :=
  ∃ A' B' C' a' f g w,
    Identical R S Q U A B C A' B' C' ∧ Program W' I (S.old Q) (S.old U) A' B' C' ∧
    Decodes W' I A' B' C' (S.old n) a' ∧ Weights W' I b μ p d ρ a' f g w ∧
    (∀ x', W'.mem x' I → ∃ x, W.mem x i ∧ Matches R S Q x x') ∧
    ∀ x y x' y', W.mem x i → W.mem y i → Matches R S Q x x' → Matches R S Q y y' →
      ((W.atPair a x y ↔ W'.atPair a' x' y') ∧
        (W.atPair a x y ↔ W'.mem y' (W'.app f x')))

theorem output {b₂ μ₂ p₂ d₂ ρ₂ : W'.obj}
    (sq : ProdSet V.toSets V.omega V.omega Q) (cube : ProdSet V.toSets V.omega Q U)
    (hn : V.mem n V.omega) (bi : Interval W.toSets i₁)
    (prog : Program W i₁ (R.old Q) (R.old U) A₁ B₁ C₁)
    (dec : Decodes W i₁ A₁ B₁ C₁ (R.old n) a₁)
    (h : Supported R s Q U A₁ B₁ C₁)
    (sp : Subproduct R R' p) (ss : V.sub s R'.bits) (cs : CodeSupport R')
    (law' : Law W' i₂ b₂ μ₂ p₂ d₂ ρ₂) :
    Output R R' Q U n i₁ a₁ A₁ B₁ C₁ i₂ b₂ μ₂ p₂ d₂ ρ₂ := by
  obtain ⟨A,B,C,eq⟩ := h.lower sp ss
  have int' := law'.1.1.1
  have pg := transfer_program sq cube sp cs eq bi int' prog
  have sq' := lift_set_product R' sq
  rw [lift_omega R'] at sq'
  obtain ⟨a,ma,ev⟩ := interpret law'.1.1 law'.2.1 sq' pg ((old_nat R' _).mpr hn)
  obtain ⟨f,g,w,wt⟩ := weigh law' ma
  refine ⟨A,B,C,a,f,g,w,eq,pg,ev,wt,fun _ hx => raise_point sq sp cs bi int' hx,?_⟩
  intro x y x' y' hx hy mx my
  have hu := mx.inside bi int' hx
  have hv := my.inside bi int' hy
  have test := reflect_event sq cube sp cs eq prog.2.2.2.2.2 dec ev hx hy hu hv mx my
  exact ⟨test,test.trans ((and_iff_right hv).symm.trans ((wt.2.2.2.2.1 _ hu).1 _).symm)⟩

end
end IU11121.Spectra.Recursive

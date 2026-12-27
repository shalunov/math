import IU11121OldTables
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

variable {W : ZFCModel.{0}} (R : RandomOver V W k)

def CommonBits {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (s Q U : V.obj) (T A B D J C : W.obj) :=
  V.sub s R.bits ∧ V.AtMost s V.omega ∧ IU11122.ListedRows V k s ∧
    OnBits R s V.omega T ∧ OnBits R s U A ∧ OnBits R s U B ∧ OnBits R s U D ∧
      OnBits R s Q J ∧ OnBits R s Q C

theorem common_bits (all : CodeSupport R)
    (sq : ProdSet V.toSets V.omega V.omega Q) (cube : ProdSet V.toSets V.omega Q U)
    {T' A' B' D' J' C' : W.obj} (ht : W.sub T' W.omega)
    (ha : W.sub A' (R.old U)) (hb : W.sub B' (R.old U)) (hd : W.sub D' (R.old U))
    (hj : W.sub J' (R.old Q)) (hc : W.sub C' (R.old Q)) :
    ∃ s, CommonBits R s Q U T' A' B' D' J' C' := by
  rw [← lift_omega R] at ht
  have qm := V.omega_square sq
  have um := ZFCModel.trans (M := V) (product_bound cube sq (V.refl_bound _) qm) qm
  have zero := V.laws.infinity.1.1
  have pair := (prod_mem sq).mpr ⟨zero,zero⟩
  have tn := (prod_mem cube).mpr ⟨zero,pair⟩
  obtain ⟨s₀,h₀,m₀,T₀⟩ := all _ (V.refl_bound _) ⟨_,zero⟩ _ ht
  obtain ⟨s₁,h₁,m₁,l₁,A₁⟩ := support_step all um ⟨_,tn⟩ ha h₀ m₀
  obtain ⟨s₂,h₂,m₂,l₂,B₂⟩ := support_step all um ⟨_,tn⟩ hb h₁ m₁
  obtain ⟨s₃,h₃,m₃,l₃,D₃⟩ := support_step all um ⟨_,tn⟩ hd h₂ m₂
  obtain ⟨s₄,h₄,m₄,l₄,J₄⟩ := support_step all qm ⟨_,pair⟩ hj h₃ m₃
  obtain ⟨s₅,h₅,m₅,l₅,C₅⟩ := support_step all qm ⟨_,pair⟩ hc h₄ m₄
  exact ⟨s₅,h₅,m₅,IU11122.list_rows R.product.1 h₅ m₅,
    (((((T₀.widen l₁).widen l₂).widen l₃).widen l₄).widen l₅),
    (((A₁.widen l₂).widen l₃).widen l₄).widen l₅,
    ((B₂.widen l₃).widen l₄).widen l₅,(D₃.widen l₄).widen l₅,J₄.widen l₅,C₅⟩

/-- All planar Borel events in the extension, including new events.
The same supported code evaluates all their point and section tests. -/
def SupportedPlanes {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k) :=
  ∀ i b p d a, BorelI W.toSets i b → Product W.toSets i b i b p d → W.mem a d →
    ∃ Q U n s T A B D J C f, ProdSet V.toSets V.omega V.omega Q ∧ ProdSet V.toSets V.omega Q U ∧
      V.mem n V.omega ∧ CommonBits R s Q U T A B D J C ∧
      PlaneCode W i a (R.old Q) (R.old U) (R.old n) T A B D J C ∧ W.Map f i b ∧
      ∀ x, W.mem x i → SectionAt W.toSets i a x (W.app f x) ∧
        ∀ y, W.mem y (W.app f x) ↔ W.mem y i ∧ ReadsAt W (R.old Q) (R.old n) T A B D J C x y

theorem support_planes (all : CodeSupport R) : SupportedPlanes R := by
  intro i b p d a bi prod ha
  obtain ⟨Q,sq⟩ := V.cartesian V.omega V.omega
  obtain ⟨U,cube⟩ := V.cartesian V.omega Q
  have sq' := lift_set_product R sq
  have cu' := lift_set_product R cube
  rw [lift_omega R] at sq' cu'
  obtain ⟨n,T,A,B,D,J,C,f,code,mf,hf⟩ := code_sections bi prod sq' cu' ha
  obtain ⟨r,hr,rfl⟩ := (R.membership _ _).mp ((lift_omega R).symm ▸ code.1)
  obtain ⟨_,ht,ha,hb,hd,hj,hc,low⟩ := code
  obtain ⟨s,hs⟩ := common_bits R all sq cube ht ha hb hd hj hc
  exact ⟨Q,U,r,s,T,A,B,D,J,C,f,sq,cube,hr,hs,
    ⟨(lift_omega R) ▸ (lift_mem R _ _).mpr hr,ht,ha,hb,hd,hj,hc,low⟩,mf,hf⟩

end
end IU11121.Spectra

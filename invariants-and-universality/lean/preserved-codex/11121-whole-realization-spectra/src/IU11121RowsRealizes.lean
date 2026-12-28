import IU11121RowsPositiveSize
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


variable {a₁ i₁ b₁ μ₁ p₁ d₁ ρ₁ X₁ Y₁ U₁ S₁ T₁ F₁ α₁ w₁ e₁ s₁ c₁ ν₁ : W.obj}

theorem large_support (cw : V.InfiniteCard w) (nw : V.Next w k)
    (nw' : W.Next w₁ (R.old k)) (pair : RichPair R i₁ b₁ μ₁ p₁ d₁ ρ₁ X₁ Y₁)
    (pr : Probability W.toSets i₁ b₁ ν₁) (na : Atomless W.toSets i₁ ν₁)
    (ma : W.mem a₁ d₁) (pos : ¬ AE W.toSets i₁ b₁ ν₁ (NullSection W i₁ μ₁ a₁)) :
    LargeDomain W w₁ i₁ μ₁ a₁ := by
  obtain ⟨e,me,he⟩ := positive_sections pair.1 ma
  have high : W.app ν₁ e ≠ W.empty := fun zero =>
    pos ⟨e,me,zero,fun x mx miss => by_contra fun no => miss ((he _).mpr ⟨mx,no⟩)⟩
  have le := diffuse_size cw nw pair pr na me high
  intro h sh
  by_contra bad
  have sub : W.sub e h := by
    intro z mz
    obtain ⟨m,no⟩ := (he _).mp mz
    exact by_contra fun n => bad ⟨z,m,n,no⟩
  exact smaller nw'.1 nw'.2.1 (ZFCModel.trans le (ZFCModel.trans (sub_bound sub) sh))

theorem simultaneous_tests (cw : V.InfiniteCard w) (nw : V.Next w k)
    (nw' : W.Next w₁ (R.old k)) (pair : RichPair R i₁ b₁ μ₁ p₁ d₁ ρ₁ X₁ Y₁)
    (tr : TotalTrace W w₁ (R.old k) i₁ b₁ μ₁ d₁ s₁ c₁)
    (pr : Probability W.toSets i₁ b₁ ν₁) (na : Atomless W.toSets i₁ ν₁) :
    SeedTests W i₁ b₁ μ₁ d₁ ν₁ s₁ := by
  intro a ma
  refine ⟨?_,tr.2.2.2.2.2 _ pr na a ma⟩
  intro pos
  obtain ⟨x,mx,_,hit⟩ := tr.2.2.2.2.1 a _ ma (large_support cw nw nw' pair pr na ma pos) nw'.2.1
  exact ⟨_,mx,hit⟩

theorem simultaneous_seed (cw : V.InfiniteCard w) (nw : V.Next w k)
    (nw' : W.Next w₁ (R.old k)) (pair : RichPair R i₁ b₁ μ₁ p₁ d₁ ρ₁ X₁ Y₁)
    (tr : TotalTrace W w₁ (R.old k) i₁ b₁ μ₁ d₁ s₁ c₁) :
    CommonSeed W.toSets i₁ b₁ μ₁ := by
  refine ⟨s₁,tr.1,?_⟩
  intro y c p d Q std prod ker
  obtain ⟨t,f,sam,rd,ok⟩ := sampler_trace pair.1.1 pair.1.2.1 std prod ker tr.1
  exact ⟨_,_,t,f,sam,rd,fun ν pr na => ok ν (simultaneous_tests cw nw nw' pair tr pr na)⟩

theorem realizes_every_kernel (cw : V.InfiniteCard w) (nw : V.Next w k)
    (nw' : W.Next w₁ (R.old k)) (pair : RichPair R i₁ b₁ μ₁ p₁ d₁ ρ₁ X₁ Y₁)
    (tr : TotalTrace W w₁ (R.old k) i₁ b₁ μ₁ d₁ s₁ c₁) :
    CommonSeed W.toSets i₁ b₁ μ₁ ∧
    ∀ y c p d Q, Standard W.toSets i₁ b₁ y c → Product W.toSets i₁ b₁ y c p d →
      Kernel W.toSets i₁ b₁ y c Q → ∃ f, Realizes W.toSets i₁ b₁ y p d μ₁ Q f := by
  have seed := simultaneous_seed cw nw nw' pair tr
  exact ⟨seed,commonSeed_specialize seed pair.1.1.2.1 (law_atomless pair.1)⟩

end
end IU11121.Spectra.FreshRows

import IU11121RowsRealBound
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


theorem second_product [Countable V.obj] (gch : V.GCH) :
    ∃ W : ZFCModel.{0}, Countable W.obj ∧ ∃ R : RandomOver V W V.omegaTwo,
      Prepared R ∧ R.old V.omegaOne = W.omegaOne ∧ R.old V.omegaTwo = W.omegaTwo ∧
      W.Equinum (W.power W.omega) W.omegaTwo ∧
      ∃ i b μ p d ρ X Y F α s c, RichPair R i b μ p d ρ X Y ∧ Assigned R i F ∧
        W.Map α i W.omegaTwo ∧ W.InjOn α i ∧
        (∀ x, W.mem x i → ¬ W.mem (W.app α x) (W.app F x) ∧ W.app s x = W.app Y (W.app α x)) ∧
        TotalTrace W W.omegaOne W.omegaTwo i b μ d s c := by
  have cw : V.InfiniteCard V.omegaOne := ⟨V.laws.omegaOne_spec.1,.inr V.laws.omegaOne_spec.2.1⟩
  have big : ¬ V.AtMost V.omegaTwo V.omega :=
    fun sm => smaller V.laws.omegaTwo_spec.1 V.laws.omegaTwo_spec.2.1
      (ZFCModel.trans sm (small_omega cw))
  obtain ⟨_,_,_,_,_,_,old,A,G,gen,cnt,prep,i,b,μ,p,d,ρ,_,_,pair⟩ := rich_product V _ big
  let W := extension A gen
  let R := randomOver old.complete A gen
  have h : Prepared R := prep
  have one : R.old V.omegaOne = W.omegaOne := (random_aleph old A gen).1
  have two : R.old V.omegaTwo = W.omegaTwo := (random_aleph old A gen).2
  have upper := real_bound R h.1.2.1 gch (fair_size old gch)
  have nw : W.Next W.omegaOne (R.old V.omegaTwo) := by rw [two];exact W.laws.omegaTwo_spec
  have inf : W.InfiniteCard W.omegaOne := ⟨W.laws.omegaOne_spec.1,.inr W.laws.omegaOne_spec.2.1⟩
  have law : Law W i b μ p d ρ := pair.1
  obtain ⟨X,Y,F,α,s,c,rich,asg,mα,iα,ev,tr⟩ := total_seed h cw V.laws.omegaTwo_spec inf nw upper law
  obtain ⟨S,T,gr⟩ := rich.2.2.1
  have eq : W.Equinum (W.power W.omega) (R.old V.omegaTwo) :=
    antisymm upper (ZFCModel.trans ⟨_,gr.1,gr.2.1⟩ (interval_size law.1.1.1 (W.refl_bound _)))
  rw [two] at eq mα tr
  exact ⟨W,cnt,R,h,one,two,eq,i,b,μ,p,d,ρ,X,Y,F,α,s,c,rich,asg,mα,iα,ev,tr⟩

end
end IU11121.Spectra.FreshRows

import IU11121RowsPrefixChoices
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


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

theorem tail_amalgamation [Countable V.obj] (d : MeasuredIteration V Z J)
    (mj : V.mem j J) (qp : Forcing.Refines d.order q p)
    (pr : Forcing.Prefix V.toSets q j u)
    (sm : V.AtMost B V.omega) (le : ∀ w, V.mem w B → Forcing.Refines d.order w p)
    (alts : PrefixAlternatives d j u B) :
    ∃ s, Forcing.Refines d.order s p ∧ Forcing.Prefix V.toSets s j u ∧
      PredenseBelow d.order s B := by
  obtain ⟨P,_⟩ := d.read j mj
  obtain ⟨A,f,mf,anti,head,meet⟩ := prefix_choices d P alts
  obtain ⟨s,ss,ps,tail⟩ := build_tail d mj P mf anti sm qp.2.1 le qp.1.1.1 pr
  obtain ⟨_,w,_,_,mw,_⟩ := alts _ (Forcing.self (valid_prefix qp.1.1 mj pr).1)
  have sp := tail_valid d mj qp ss ps pr tail mw (le _ mw)
  refine ⟨s,sp,ps,?_⟩
  intro r rs
  obtain ⟨v,pv⟩ := prefix_exists V r j
  have vu := (rs.2.2.2 j mj v u pv ps).1
  obtain ⟨G,g,vg⟩ := generate _ vu.1
  obtain ⟨a,ag,ma⟩ := meet G g (g.weaker _ vg _ vu)
  obtain ⟨l,_,lv,la⟩ := g.directed v vg a ag
  obtain ⟨t,tr,pt⟩ := lift_initial mj rs.1 pv lv
  obtain ⟨b,pb,ab⟩ := head a ma
  have m := (mf.2 _ ma).1
  exact ⟨_,t,m,tr,tail_match d mj P tail m (le _ m) (mf.2 _ ma).2 pb ab
    (tr.trans rs) pt la⟩

end
end IU11121.Spectra.FreshRows

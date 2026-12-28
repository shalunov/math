import IU11121RowsTailSpec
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

theorem sub_later (ord : V.Ordinal J) (mj : V.mem j J) (mk : V.mem k J)
    (no : ¬ V.mem k j) : V.sub j k := by
  rcases ord.2.2 _ _ mj mk with rfl|jk|kj
  · exact fun _ m => m
  · exact (ord_mem ord mk).1 _ jk
  exact (no kj).elim

def BuiltTail (d : MeasuredIteration V Z J) (E j f p B s : V.obj) :=
  (∀ w, V.mem w B → ∀ k, ¬V.mem k j → Dom V.toSets w k → Dom V.toSets s k) ∧
  ∀ k, ¬V.mem k j → Dom V.toSets s k →
    TailRow V (tailEnv d E j f p) k (V.app s k)

theorem build_tail [Countable V.obj] (d : MeasuredIteration V Z J)
    (mj : V.mem j J) (P : Presentation (d.stages j).forcing)
    (mf : V.Map f A B) (anti : ApartConditions V P.edges A)
    (sm : V.AtMost B V.omega) (hp : d.order.valid p)
    (le : ∀ w, V.mem w B → Forcing.Refines d.order w p)
    (sq : Supported V J q) (pr : Forcing.Prefix V.toSets q j u) :
    ∃ s, Supported V J s ∧ Forcing.Prefix V.toSets s j u ∧ BuiltTail d P.edges j f p B s := by
  obtain ⟨T,sub,bnd,dom⟩ := support_union (J:=J) sm (fun _ m => (le _ m).1.1.1)
  obtain ⟨S,hS⟩ := V.cut T (V.env j) (fun z => ¬V.mem (z 0) (z 1)) (by sets16410)
  have ss : V.sub S T := fun _ m => ((hS _).mp m).1
  obtain ⟨C,t,mt,ev⟩ := witness_function (A:=S) (tailRowD V) (tailEnv d P.edges j f p)
    (fun k m => tail_row d mj (sub _ (ss _ m))
      (sub_later d.ord mj (sub _ (ss _ m)) ((hS _).mp m).2) P mf anti hp le)
  have st : Supported V J t :=
    ⟨S,C,fun _ m => sub _ (ss _ m),ZFCModel.trans (sub_bound ss) bnd,mt⟩
  obtain ⟨s,hs,pre,tail,back⟩ := stage_splice st (sq.initial pr) (d.ord.1 _ mj)
    (fun k mk h => (((hS _).mp (pair_domain mt (st.at h)).1).2 mk).elim)
  refine ⟨s,hs,pre,?_,?_⟩
  · intro w mw k no dk
    have mk := (hS _).mpr ⟨(dom _).mpr ⟨w,mw,dk⟩,no⟩
    exact back _ ⟨_,(mt.2 _ mk).2⟩
  intro k no dk
  have e := (tail _ no _).mp (hs.at dk)
  rw [← map_at mt e]
  exact ev _ (pair_domain mt e).1

end
end IU11121.Spectra.FreshRows

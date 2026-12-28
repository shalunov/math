import IU11121RowsStreamReduction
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

theorem trans_child (tr : V.isTrans T) (mt : V.mem x T) (k : V.atPair x y p) :
    V.mem y T := by
  have j := tr _ mt _ k
  have m := tr _ j _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact tr _ m _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))

theorem entry_minimal (tr : V.isTrans T) (sub : V.sub B T) (mb : V.mem x B) :
    ∃ a, V.mem a B ∧ ∀ y p, V.atPair a y p → ¬ V.mem y B := by
  obtain ⟨S,rd⟩ := V.cut T (V.env B)
    (fun z => V.mem (z 0) (z 1) ∨ ∃ y, V.mem y (z 0) ∧
      (V.mem y (z 1) ∨ ∃ w, V.mem w y ∧ V.mem w (z 1))) (by sets16410)
  have m := (rd _).mpr ⟨sub _ mb,.inl mb⟩
  obtain ⟨a,ma,no⟩ := V.laws.foundation S (fun e => V.laws.empty_spec _ (e ▸ m))
  obtain ⟨mt,b|⟨y,my,z⟩⟩ := (rd _).mp ma
  · refine ⟨a,b,?_⟩
    intro y p k bad
    exact no _ k ((rd _).mpr ⟨tr _ mt _ k,.inr ⟨V.pair y p,
      (V.laws.pair_spec _ _ _).mpr (.inr rfl),.inr ⟨y,(V.laws.pair_spec _ _ _).mpr (.inl rfl),bad⟩⟩⟩)
  apply (no _ my _).elim
  refine (rd _).mpr ⟨tr _ mt _ my,?_⟩
  exact z.imp_right fun ⟨w,mw,k⟩ => ⟨w,mw,.inl k⟩

def ValuationTable (V : ZFCModel.{0}) (G T : V.obj) :=
  ∀ x y, V.atPair T x y →
    (∀ a p, V.atPair x a p → V.mem p G → ∃ b, V.mem b y ∧ V.atPair T a b) ∧
    (∀ b, V.mem b y → ∃ a p, V.atPair x a p ∧ V.mem p G ∧ V.atPair T a b)

def Valued (V : ZFCModel.{0}) (G x y : V.obj) :=
  ∃ T, ValuationTable V G T ∧ V.atPair T x y

theorem dValued (V : ZFCModel.{0}) (g i j : ℕ) :
    V.D (fun z => Valued V (z g) (z i) (z j)) := by
  unfold Valued ValuationTable
  sets16410

theorem valuation_family (all : ∀ x, V.mem x X → ∃ y, Valued V G x y) :
    ∃ T, ValuationTable V G T ∧ ∀ x, V.mem x X → ∃ y, V.atPair T x y := by
  let rel : GroundRelation V := fun e x T => ValuationTable V (e 0) T ∧ ∃ y, V.atPair T x y
  have dr : InternallyCodedRelation V rel := by
    intro idx i j
    unfold rel ValuationTable
    sets16410
  obtain ⟨W₀,bound⟩ := ground_internal_witness_bound (ground_transitive_cover V) dr (V.env G) X
  obtain ⟨B,rd⟩ := V.cut W₀ (V.env G) (fun z => ValuationTable V (z 1) (z 0))
    (by unfold ValuationTable; sets16410)
  let T := V.sUnion B
  have up {A a b} (m : V.mem A B) (k : V.atPair A a b) : V.atPair T a b :=
    (V.laws.union_spec _ _).mpr ⟨A,m,k⟩
  refine ⟨T,?_,?_⟩
  · intro x y m
    obtain ⟨A,ma,ax⟩ := (V.laws.union_spec _ _).mp m
    have v := ((rd _).mp ma).2 x y ax
    constructor
    · intro a p h k
      obtain ⟨b,mb,w⟩ := v.1 _ _ h k
      exact ⟨b,mb,up ma w⟩
    intro b mb
    obtain ⟨a,p,h,k,w⟩ := v.2 _ mb
    exact ⟨a,p,h,k,up ma w⟩
  intro x mx
  obtain ⟨y,A,tab,e⟩ := all _ mx
  obtain ⟨Q,mq,t,z,mz⟩ := bound _ mx ⟨A,tab,y,e⟩
  exact ⟨_,up ((rd _).mpr ⟨mq,t⟩) mz⟩

end
end IU11121.Spectra.FreshRows

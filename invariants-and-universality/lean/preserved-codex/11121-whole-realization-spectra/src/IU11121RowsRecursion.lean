import IU11121RowsHistoryValue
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
variable {L₀ : GroundStep V} {σ : ℕ → V.obj}


theorem history_exists (d : StepCode V L₀) (func : FunctionalStep V L₀ σ)
    (ord : V.Ordinal J) : ∃ f, History V L₀ σ J f := by
  obtain ⟨B,hB⟩ := V.cut J σ (fun z => ¬ ∃ y, HistoryValue V L₀ (fun n => z (n+1)) (z 0) y)
    (D.some (historyValueD d (fun i => i+2) 1 0)).neg
  have fail (i) : V.mem i B ↔ V.mem i J ∧ ¬ ∃ y, HistoryValue V L₀ σ i y := hB i
  apply assemble_history d func ord
  intro j mj
  by_contra no
  obtain ⟨i,mi,min⟩ := V.laws.foundation B (nonempty_set ((fail j).mpr ⟨mj,no⟩))
  obtain ⟨mem,bad⟩ := (fail i).mp mi
  obtain ⟨f,hf⟩ := assemble_history d func (ord_mem ord mem) (by
    intro t mt
    by_contra k
    exact min t mt ((fail _).mpr ⟨ord.1 _ mem _ mt,k⟩))
  obtain ⟨y,h⟩ := (func i f).exists
  exact bad ⟨y,f,hf,h⟩

theorem rank_envelope (V : ZFCModel.{0}) (x : V.obj) :
    ∃ a B, V.Ordinal a ∧ RankStage V a B ∧ V.sub x B := by
  obtain ⟨a,oa,D,R,i,f,T,s,mi,rel,col,at'⟩ :=
    stage_member_some_ordinal (ground_transitive_cover V) x
  obtain ⟨B,rank,_⟩ := rank_stage_exists V a
  refine ⟨a,B,oa,rank,?_⟩
  intro z mz
  have inT := col.2.2.1 _ (pair_domain col.1 at').2 _ mz
  obtain ⟨j,mj,h⟩ := col.2.1 _ inT
  exact (rank _).mpr ⟨D,R,j,f,T,s,mj,rel,col,h⟩

def AdmittedHistory (V : ZFCModel.{0}) (i h f : V.obj) :=
  (∃ r, V.Map f i r) ∧
    ∀ j x, V.atPair f j x → ∃ B, V.atPair h j B ∧ V.mem x B

def Enough (V : ZFCModel.{0}) (L : GroundStep V) (e : ℕ → V.obj) (i h B : V.obj) :=
  ∀ f, AdmittedHistory V i h f → (∃ y, L e i f y) → ∃ y, V.mem y B ∧ L e i f y

theorem enoughD (d : StepCode V L₀) (ι : ℕ → ℕ) (i h B : ℕ) :
    V.D (fun z => Enough V L₀ (fun n => z (ι n)) (z i) (z h) (z B)) := by
  unfold Enough
  apply D.every
  apply D.imp
  · unfold AdmittedHistory
    sets16410
  exact (D.some (d (fun n => ι n+2) (i+2) 1 0)).imp
    (D.some ((D.atom V 0 (B+2)).both (d (fun n => ι n+2) (i+2) 1 0)))

theorem enough_exists (d : StepCode V L₀) (e : ℕ → V.obj) (i h : V.obj) :
    ∃ a B, V.Ordinal a ∧ RankStage V a B ∧ Enough V L₀ e i h B := by
  obtain ⟨U,tr,m⟩ := ground_transitive_cover V h
  obtain ⟨X,prod⟩ := V.cartesian i U
  let rel : GroundRelation V := fun z f y => L₀ (fun n => z (n+1)) (z 0) f y
  have code : InternallyCodedRelation V rel := fun ι f y => d (fun n => ι (n+1)) (ι 0) f y
  obtain ⟨W,col⟩ := ground_internal_witness_bound (ground_transitive_cover V)
    code (push i e) (V.power X)
  obtain ⟨a,B,ord,rank,sub⟩ := rank_envelope V W
  refine ⟨a,B,ord,rank,?_⟩
  rintro f ⟨⟨_,mf⟩,values⟩ ex
  have bound : V.mem f (V.power X) := by
    apply (V.laws.power_spec _ _).mpr
    intro z mz
    obtain ⟨j,mj,rfl⟩ := mf.1 _ mz
    obtain ⟨b,at',mb⟩ := values _ _ (mf.2 _ mj).2
    exact (product_entry prod _ _).mpr ⟨mj,tr _ (table_value_in_hull tr m at') _ mb⟩
  obtain ⟨y,my,v⟩ := col f bound ex
  exact ⟨y,sub _ my,v⟩

end
end IU11121.Spectra.FreshRows

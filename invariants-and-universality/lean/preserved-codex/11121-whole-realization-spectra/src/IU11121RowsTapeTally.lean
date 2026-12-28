import IU11121RowsTapeCounts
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


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {R : V.obj} {side : Bool}

def TapeSuccess (V : ZFCModel.{0}) (κ : Measured.Kind) (N p T B l E : V.obj) :=
  ∀ w, V.mem w E → ∀ s k, V.mem s T → Node V.toSets κ N s k →
    MatchesTape V p T s w → V.sub k l →
    ¬ V.mem s B ∧ (V.mem k l → ∃ v, Child V.toSets κ N T s k v ∧ MatchesTape V p T v w)

theorem tape_tally (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (ol : V.Ordinal l) (sp : Space V K Y) (fe : FiniteSet V E) (sub : V.sub E Y)
    (hit : TapeSuccess V κ N p T B l E) (fc : TapeCounts V p T E B f)
    (ms : V.mem s T) (cell : InternalTree.Cell V.toSets p s k n g P)
    (below : V.mem k l) (ch : ChildrenAt V κ N T s k A) :
    Tally V A (amountAt V f) (amountAt V f s) := by
  obtain ⟨L,pt⟩ := tape_part std p T E s
  have fl := fin_sub fe (show V.sub L E from fun _ m => ((pt _).mp m).1)
  have nd := (cell_data tree ms cell).1
  have step (w) (m : V.mem w L) := hit _ ((pt _).mp m).1 s k ms nd
    ((pt _).mp m).2 (ol.1 _ below)
  obtain ⟨R,hr⟩ := V.relate L A (push p (V.env T))
    (fun z => MatchesTape V (z 2) (z 3) (z 1) (z 0)) (by apply matchesTapeD std)
  change V.Rel L A R (fun w v => MatchesTape V p T v w) at hr
  obtain ⟨q,mq,ev⟩ := select hr (by
    intro w m
    obtain ⟨v,cv,t⟩ := (step _ m).2 below
    exact ⟨v,(ch _).mpr cv,t⟩)
  refine ⟨L,q,fl,mq,(fc.value ms pt (fun _ m => (step _ m).1)).symm,?_⟩
  intro v S mv part
  have cv := (ch _).mp mv
  have ps : TapePart V p T E v S := by
    intro w
    rw [part]
    constructor
    · intro a
      have m := (pair_domain mq a).1
      exact ⟨((pt _).mp m).1,map_at mq a ▸ ev _ m⟩
    rintro ⟨me,t⟩
    have m := (pt _).mpr ⟨me,t.initial cv.2.2⟩
    have eq := tape_unique sc tree ms cell ((sp _).mp (sub _ me))
      ((ch _).mp (mq.2 _ m).1) cv (ev _ m) t
    exact eq ▸ (mq.2 _ m).2
  have le : V.sub (V.succ k) l := by
    intro x mx
    rcases (V.mem_succ _ _).mp mx with a|rfl
    · exact ol.1 _ below _ a
    exact below
  exact (fc.value cv.1 ps (fun _ m => (hit _ ((ps _).mp m).1 _ _ cv.1 cv.2.1
    ((ps _).mp m).2 le).1)).symm

theorem tape_balance (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (sp : Space V K Y) (fin : FiniteSet V K) (sub : V.sub D Y)
    (localD : RowLocal V Y D k) (fc : TapeCounts V p T D V.empty f)
    (ms : V.mem s T) (cell : InternalTree.Cell V.toSets p s k n g P)
    (cover : ∀ j, V.mem j (arity V.toSets κ N k) → V.atPair K k j)
    (all : Space V (arity V.toSets κ N k) F) (cv : Child V.toSets κ N T s k v) :
    amountAt V f v * number V F = amountAt V f s * internalExp 2 (number V g) := by
  obtain ⟨A,a⟩ := tape_part std p T D s
  obtain ⟨E,e⟩ := tape_part std p T D v
  obtain ⟨nd,cr,pos⟩ := cell_data tree ms cell
  obtain ⟨my,gy⟩ := cr.2.2.2.2.1 _ ((pos _).mpr ⟨v,cv,rfl⟩)
  rw [(fc.2 _ ms).2 (V.laws.empty_spec _) A a,(fc.2 _ cv.1).2 (V.laws.empty_spec _) E e]
  apply free_balance sp fin (D:=A) (fun _ m => sub _ ((a _).mp m).1) _ nd.1 cover
    (finite_num V (arity_number sc κ nd.1)) all cr.2.2.1 my gy
  · intro w
    rw [e,a,tape_child sc tree ms cell cv,and_assoc]
  intro w x mw mx eq
  rw [a,a,localD w x mw mx eq]
  exact and_congr Iff.rfl ⟨fun t => t.before nd eq,
    fun t => t.before nd (fun i j y m => (eq i j y m).symm)⟩

end
end IU11121.Spectra.FreshRows

import IU11121RowsCommonBounds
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

def PriorBelow (d : MeasuredIteration V Z J) (s F k : V.obj) :=
  ∀ i, V.mem i k → ∀ p, V.mem p F → PrefixStep V d.stages i s p

theorem prior_induction (d : MeasuredIteration V Z J) (s F : V.obj)
    (step : ∀ k, V.mem k J → PriorBelow d s F k →
      ∀ p, V.mem p F → PrefixStep V d.stages k s p) : PriorBelow d s F J := by
  obtain ⟨_,mf⟩ := d.run.1
  obtain ⟨C,E,A,B,cols⟩ := record_columns mf d.run.records
  obtain ⟨tab⟩ := columns_table d.run.records d.read cols
  obtain ⟨X,hX⟩ := V.cut J (push E (push s (V.env F)))
    (fun z => ¬∀ p, V.mem p (z 3) → ∀ u v, Forcing.Prefix V.toSets (z 2) (z 0) u →
      Forcing.Prefix V.toSets p (z 0) v →
      ∃ e, V.atPair (z 1) (z 0) e ∧ V.atPair e u v) (by unfold Forcing.Prefix;sets16410)
  have bad (k) : V.mem k X ↔ V.mem k J ∧ ¬ ∀ p, V.mem p F → PrefixStep V d.stages k s p := by
    refine (hX k).trans (and_congr_right fun mk => not_congr ?_)
    constructor
    · intro ok p mp u v pu pv
      obtain ⟨e,m,h⟩ := ok p mp u v pu pv
      rw [(tab.edges k mk _).mp m] at h
      exact ((tab.code k mk).edge _ _).mp h
    intro ok p mp u v pu pv
    exact ⟨_,(tab.edges k mk _).mpr rfl,((tab.code k mk).edge _ _).mpr
      (ok _ mp _ _ pu pv)⟩
  intro k mk
  by_contra h
  obtain ⟨i,mi,small⟩ := V.laws.foundation X (nonempty_set ((bad _).mpr ⟨mk,h⟩))
  obtain ⟨mem,no⟩ := (bad _).mp mi
  exact no (step i mem fun j mj => Classical.byContradiction fun miss =>
    small _ mj ((bad _).mpr ⟨d.ord.1 _ mem _ mj,miss⟩))

def AllActions (d : MeasuredIteration V Z J) (s F : V.obj) :=
  ∀ i, V.mem i J → ∀ u, Forcing.Prefix V.toSets s i u →
    (∀ p, V.mem p F → PrefixStep V d.stages i s p) →
    ∀ p, V.mem p F → ActionAt V d.stages i u s p

theorem prefix_actions [Countable V.obj] (d : MeasuredIteration V Z J)
    (valid : ∀ p, V.mem p F → d.order.valid p) (ss : Supported V J s)
    (dom : ∀ p, V.mem p F → ∀ i, Dom V.toSets p i → Dom V.toSets s i)
    (bounds : NameBounds d s) (act : AllActions d s F)
    (mk : V.mem k J) (prev : PriorBelow d s F k) (mp : V.mem p F) :
    PrefixStep V d.stages k s p := by
  intro r q pr pq
  obtain ⟨H,B,c,e,a,b,row⟩ := d.run.records k mk
  have cv := d.coherent mk row
  have vq := (cv.1 _).mp (valid_prefix (valid _ mp).1 mk pq).1
  have sr := ss.initial pr
  have sp : Supported V J p := (valid _ mp).1.1
  have sq := sp.initial pq
  have ed (i) (di : Dom V.toSets q i) : Dom V.toSets r i :=
    (prefix_dom pr).mpr ⟨dom p mp i ((prefix_dom pq).mp di).1,((prefix_dom pq).mp di).2⟩
  have inc (i) (mi : V.mem i k) := (ord_mem d.ord mk).1 _ mi
  have ok (i) (mi : V.mem i k) : PrefixStep V d.stages i r q :=
    fun u v pu pv => prev i mi _ mp _ _ (prefix_cut pr pu (inc i mi)) (prefix_cut pq pv (inc i mi))
  have actions : ActionRule V k d.stages r q := by
    intro i mi u v pu _ _
    have h := act _ (d.ord.1 _ mk _ mi) _ (prefix_cut pr pu (inc _ mi)) (prev i mi) _ mp
    constructor
    · intro dr
      rw [ss.prefix_value pr dr]
      exact h.1 ((prefix_dom pr).mp dr).1
    intro dq
    rw [ss.prefix_value pr (ed _ dq),sp.prefix_value pq dq]
    exact h.2 ((prefix_dom pq).mp dq).1
  obtain ⟨vr,le⟩ := partial_refinement vq.1 sr ed actions (ord_mem d.ord mk)
    (fun _ h => h) ok sr.full sq.full (B:=B) (fun _ _ m =>
      bounds.2 _ mk _ _ _ _ _ _ row _ _ ((prefix_at pr).mp m).2 ((prefix_at pr).mp m).1)
  exact (cv.2 _ _).mpr ⟨vr,vq,le⟩

end
end IU11121.Spectra.FreshRows

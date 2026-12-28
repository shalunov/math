import IU11121RowsPartialRefinement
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
variable {O : Forcing.Order V.toSets} {P : Presentation O} {G₀ : Set V.obj}

variable {κ : Measured.Kind} {φ : Formula}
open IU11121.InternalTree
variable {c₀ e₀ a₀ b₀ c₁ e₁ a₁ b₁ h₀ h₁ B₀ B₁ : V.obj}
variable {ψ : Formula}

variable {st : V.obj → Forcing.Stage V.toSets}
variable {D₀ : MeasuredIteration V Z J}

theorem bad_prefix_set (d : MeasuredIteration V Z J) (s p : V.obj) :
    ∃ X, ∀ i, V.mem i X ↔ V.mem i J ∧ ¬ PrefixStep V d.stages i s p := by
  obtain ⟨_,mf⟩ := d.run.1
  obtain ⟨C,E,A,B,cols⟩ := record_columns mf d.run.records
  obtain ⟨tab⟩ := columns_table d.run.records d.read cols
  obtain ⟨X,hX⟩ := V.cut J (push E (push s (V.env p)))
    (fun z => ¬∀ u v, Forcing.Prefix V.toSets (z 2) (z 0) u →
      Forcing.Prefix V.toSets (z 3) (z 0) v →
      ∃ e, V.atPair (z 1) (z 0) e ∧ V.atPair e u v) (by unfold Forcing.Prefix;sets16410)
  refine ⟨X,?_⟩
  intro i
  refine (hX i).trans (and_congr_right fun mi => not_congr ?_)
  constructor
  · intro ok u v pu pv
    obtain ⟨e,m,h⟩ := ok u v pu pv
    rw [(tab.edges i mi _).mp m] at h
    exact ((tab.code i mi).edge _ _).mp h
  intro ok u v pu pv
  exact ⟨_,(tab.edges i mi _).mpr rfl,((tab.code i mi).edge _ _).mpr (ok _ _ pu pv)⟩

theorem refine_by_actions [Countable V.obj] (hp : D₀.order.valid p) (ss : Supported V J s)
    (dom : ∀ i, Dom V.toSets p i → Dom V.toSets s i)
    (bounds : NameBounds D₀ s) (act : ActionRule V J D₀.stages s p) :
    Forcing.Refines D₀.order s p := by
  obtain ⟨X,hX⟩ := bad_prefix_set D₀ s p
  have all (i) (mi : V.mem i J) : PrefixStep V D₀.stages i s p := by
    by_contra no
    obtain ⟨k,mk,min⟩ := V.laws.foundation X (nonempty_set ((hX _).mpr ⟨mi,no⟩))
    obtain ⟨mem,fail⟩ := (hX _).mp mk
    obtain ⟨H,B,c,e,a,b,row⟩ := D₀.run.records k mem
    have sub := D₀.ord.1 _ mem
    have ok (j) (mj : V.mem j k) : PrefixStep V D₀.stages j s p :=
      Classical.byContradiction fun bad => min j mj ((hX j).mpr ⟨sub _ mj,bad⟩)
    apply fail
    intro r q pr pq
    obtain ⟨val,ext⟩ := partial_refinement hp.1 ss dom act (ord_mem D₀.ord mem)
      sub ok pr pq (B:=B) (fun _ _ m =>
        bounds.2 k mem _ _ _ _ _ _ row _ _ ((prefix_at pr).mp m).2 ((prefix_at pr).mp m).1)
    have good := ((D₀.coherent mem row).1 _).mp (valid_prefix hp.1 mem pq).1
    exact ((D₀.coherent mem row).2 _ _).mpr ⟨val,good,ext⟩
  have sp : Supported V J p := hp.1.1
  obtain ⟨v,ext⟩ := partial_refinement hp.1 ss dom act D₀.ord
    (fun _ m => m) all ss.full sp.full bounds.1
  exact ⟨v,hp,ext⟩

theorem same_action (hp : Forcing.Condition st J p) (ss : Supported V J s)
    (mi : V.mem i J) (pv : Forcing.Prefix V.toSets p i v)
    (ref : Forcing.Refines (st i).forcing u v)
    (same : ∀ x, V.atPair s i x ↔ V.atPair p i x) : ActionAt V st i u s p := by
  have sp : Supported V J p := hp.1
  have eq (m : Dom V.toSets p i) : V.app s i = V.app p i :=
    ss.eval ((same _).mpr (sp.at m))
  have accepted (m : Dom V.toSets p i) (G) (g : Generic (st i).forcing G) (mu : u ∈ G) :=
    (valid_prefix hp mi pv).2 m G g (g.weaker _ mu _ ref)
  constructor
  · rintro ⟨x,h⟩ G g mu
    have m : Dom V.toSets p i := ⟨x,(same x).mp h⟩
    rw [eq m]
    exact accepted m G g mu
  intro m G g mu
  rw [eq m]
  exact (st i).reflexive G g _ (accepted m G g mu)

end
end IU11121.Spectra.FreshRows

import IU11121RowsPartialPrefix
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

def ActionAt (V : ZFCModel.{0}) (st : V.obj → Forcing.Stage V.toSets) (i r s p : V.obj) :=
  (Dom V.toSets s i → ∀ G (g : Generic (st i).forcing G), r ∈ G →
    g.mem (g.name (V.app s i)) (g.name (st i).carrier)) ∧
  (Dom V.toSets p i → ∀ G (g : Generic (st i).forcing G), r ∈ G →
    HasEdge g.mem (g.name (st i).relation) (g.name (V.app s i)) (g.name (V.app p i)))

def NameBounds (D : MeasuredIteration V Z J) (s : V.obj) :=
  (∀ i a, V.atPair s i a → V.mem a D.names) ∧
  ∀ i, V.mem i J → ∀ H B c e a b, V.atPair D.history i (stageRecord V H B c e a b) →
    ∀ j x, V.mem j i → V.atPair s j x → V.mem x B

theorem valid_prefix (hp : Forcing.Condition st J p) (mi : V.mem i J)
    (pre : Forcing.Prefix V.toSets p i u) :
    (st i).forcing.valid u ∧
    (Dom V.toSets p i → ∀ G (g : Generic (st i).forcing G), u ∈ G →
      g.mem (g.name (V.app p i)) (g.name (st i).carrier)) := by
  obtain ⟨v,pv,k⟩ := hp.2 _ mi
  rw [unique_prefix V.laws pre pv]
  exact k

theorem condition_bounds [Countable V.obj] (hp : D₀.order.valid p) : NameBounds D₀ p := by
  refine ⟨hp.2,?_⟩
  intro i mi H B c e a b row j x ji at'
  obtain ⟨r,pre⟩ := prefix_exists V p i
  have val := (valid_prefix hp.1 mi pre).1
  exact (((D₀.coherent mi row).1 _).mp val).2 j x ((prefix_at pre).mpr ⟨at',ji⟩)

def PrefixStep (V : ZFCModel.{0}) (st : V.obj → Forcing.Stage V.toSets) (i s p : V.obj) :=
  ∀ u v, Forcing.Prefix V.toSets s i u → Forcing.Prefix V.toSets p i v →
    Forcing.Refines (st i).forcing u v

def ActionRule (V : ZFCModel.{0}) (J : V.obj) (st : V.obj → Forcing.Stage V.toSets) (s p : V.obj) :=
  ∀ i, V.mem i J → ∀ u v, Forcing.Prefix V.toSets s i u → Forcing.Prefix V.toSets p i v →
    Forcing.Refines (st i).forcing u v → ActionAt V st i u s p

theorem partial_refinement (hp : Forcing.Condition st J p) (ss : Supported V J s)
    (dom : ∀ i, Dom V.toSets p i → Dom V.toSets s i)
    (act : ActionRule V J st s p) (ord : V.Ordinal k) (sub : V.sub k J) (ok : ∀ i, V.mem i k → PrefixStep V st i s p)
    (pr : Forcing.Prefix V.toSets s k r) (pq : Forcing.Prefix V.toSets p k q)
    (bound : ∀ i x, V.atPair r i x → V.mem x B) :
    (smallSegment V st k B).valid r ∧ Forcing.Extension st k r q := by
  have sp : Supported V J p := hp.1
  refine ⟨⟨⟨(ss.initial pr),?_⟩,bound⟩,?_,?_⟩
  · intro i mi
    obtain ⟨u,pu⟩ := prefix_exists V r i
    obtain ⟨v,pv⟩ := prefix_exists V p i
    have su := prefix_cut pr pu (ord.1 _ mi)
    have ref := ok _ mi _ _ su pv
    refine ⟨u,pu,ref.1,?_⟩
    intro d
    rw [ss.prefix_value pr d]
    exact (act _ (sub _ mi) _ _ su pv ref).1 ((prefix_dom pr).mp d).1
  · intro i d
    obtain ⟨a,b⟩ := (prefix_dom pq).mp d
    exact (prefix_dom pr).mpr ⟨dom _ a,b⟩
  intro i mi u v pu pv
  have su := prefix_cut pr pu (ord.1 _ mi)
  have tv := prefix_cut pq pv (ord.1 _ mi)
  have ref := ok _ mi _ _ su tv
  refine ⟨ref,?_⟩
  intro d
  obtain ⟨pd,id'⟩ := (prefix_dom pq).mp d
  rw [sp.prefix_value pq d,ss.prefix_value pr ((prefix_dom pr).mpr ⟨dom _ pd,id'⟩)]
  exact (act _ (sub _ mi) _ _ su tv ref).2 pd

end
end IU11121.Spectra.FreshRows

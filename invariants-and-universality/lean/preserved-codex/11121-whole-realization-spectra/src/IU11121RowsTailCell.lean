import IU11121RowsGuardedCell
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

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

theorem refines_by_cells (cp : Condition V.toSets κ Φ N p)
    (occ : ∀ x, V.mem x p → ∃ r, Condition V.toSets κ Φ N r ∧ V.mem x r ∧
      InternalTree.Refines V.toSets r q) :
    InternalTree.Refines V.toSets p q := by
  obtain ⟨_,_,tr,_⟩ := cp
  obtain ⟨_,mp⟩ := tr.1
  rintro s ⟨z,sz⟩
  obtain ⟨r,⟨_,_,t,_⟩,mark,le⟩ := occ _ sz
  obtain ⟨_,mr⟩ := t.1
  change V.atPair r s z at mark
  have e := (map_at mr mark).trans (map_at mp sz).symm
  have refine := le _ ⟨_,mark⟩
  exact ⟨refine.1,fun k n g P h => refine.2 k n g P (e.trans h)⟩

def OnRun (V : ZFCModel.{0}) (f i : V.obj) (G : Set V.obj) :=
  ∀ n : Iℕ V, ∀ u, Forcing.Prefix V.toSets (V.app f n.val) i u → u ∈ G

def RunDomain (V : ZFCModel.{0}) (f i : V.obj) :=
  ∃ a : Iℕ V, Dom V.toSets (V.app f a.val) i

def CellTail (d : MeasuredIteration V Z J) (f i : V.obj)
    {G : Set V.obj} (g : Generic (d.stages i).forcing G) (x : g.Domain) :=
  ∃ k : Iℕ V, ∀ a : Iℕ V, k ≤ a → g.mem x (g.name (V.app (V.app f a.val) i))

def CellOften (d : MeasuredIteration V Z J) (f i : V.obj)
    {G : Set V.obj} (g : Generic (d.stages i).forcing G) (x : g.Domain) :=
  ∀ k : Iℕ V, ∃ a : Iℕ V, k ≤ a ∧ g.mem x (g.name (V.app (V.app f a.val) i))

theorem IterationRun.on_carrier (run : IterationRun D₀ book f) (mi : V.mem i J)
    (gen : Generic (D₀.stages i).forcing G₀) (all : OnRun V f i G₀)
    (a : Iℕ V) (da : Dom V.toSets (V.app f a.val) i) :
    gen.mem (gen.name (V.app (V.app f a.val) i)) (gen.name (D₀.stages i).carrier) := by
  obtain ⟨u,pu⟩ := prefix_exists V (V.app f a.val) i
  exact (valid_prefix (run.2.1 a).1 mi pu).2 da _ gen (all a _ pu)

theorem IterationRun.on_edge (run : IterationRun D₀ book f) (mi : V.mem i J)
    (gen : Generic (D₀.stages i).forcing G₀) (all : OnRun V f i G₀)
    (le : α ≤ β) (da : Dom V.toSets (V.app f α.val) i) :
    HasEdge gen.mem (gen.name (D₀.stages i).relation) (gen.name (V.app (V.app f β.val) i))
      (gen.name (V.app (V.app f α.val) i)) := by
  obtain ⟨v,pv⟩ := prefix_exists V (V.app f β.val) i
  obtain ⟨u,pu⟩ := prefix_exists V (V.app f α.val) i
  exact ((run.2.2.1 _ _ le).2.2.2 i mi _ _ pv pu).2 da _ gen (all _ _ pv)

end
end IU11121.Spectra.FreshRows

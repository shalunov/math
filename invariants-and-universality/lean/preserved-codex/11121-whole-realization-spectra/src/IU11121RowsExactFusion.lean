import IU11121RowsLastMap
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

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

structure ExactFusion (d : MeasuredIteration V Z J) (f s : V.obj) : Prop where
  valid : d.order.valid s
  domain : ∀ i, Dom V.toSets s i ↔ RunDomain V f i
  below : ∀ n : Iℕ V, Forcing.Refines d.order s (V.app f n.val)
  exactAt : ∀ i, Dom V.toSets s i → ExactCoordinate d f s i

theorem exact_fusion [Countable V.obj] (run : IterationRun D₀ book f) :
    ∃ s, ExactFusion D₀ f s := by
  obtain ⟨F,sm,rng⟩ := run.range
  have valid (p) (mp : V.mem p F) : D₀.order.valid p := by
    obtain ⟨n,rfl⟩ := (rng _).mp mp
    exact run.2.1 n
  have inside (n : Iℕ V) := (rng _).mpr ⟨n,rfl⟩
  obtain ⟨I,sub,small,total⟩ := support_union (J:=J) sm (fun p m => (valid p m).1.1)
  have act (i) : V.mem i I ↔ RunDomain V f i := by
    refine (total _).trans ⟨?_,?_⟩
    · rintro ⟨p,mp,d⟩
      obtain ⟨n,rfl⟩ := (rng _).mp mp
      exact ⟨n,d⟩
    rintro ⟨n,d⟩
    exact ⟨_,inside n,d⟩
  obtain ⟨s,ss,bd,dom,tail⟩ := last_map run sub small (fun i => (act i).mp)
  have ds (p) (mp : V.mem p F) i (d : Dom V.toSets p i) : Dom V.toSets s i :=
    (dom _).mpr ((total _).mpr ⟨p,mp,d⟩)
  have le (n : Iℕ V) : Forcing.Refines D₀.order s (V.app f n.val) := by
    refine lower_actions D₀ valid ss ds bd ?_ _ (inside n)
    intro i mi u pu all p mp
    have seen {G : Set V.obj} (g : Generic (D₀.stages i).forcing G) (gu : u ∈ G) :
        OnRun V f i G := fun a v pv => g.weaker _ gu _ (all _ (inside a) u v pu pv)
    constructor
    · exact fun m _ g gu => (tail i ((dom _).mp m) _ g (seen g gu)).1
    obtain ⟨a,rfl⟩ := (rng _).mp mp
    intro d G g gu
    obtain ⟨mq,hq⟩ := tail i ((dom _).mp (ds _ mp i d)) _ g (seen g gu)
    refine run.frequently_below mi g (seen g gu) mq ?_ a d
    intro z mz l
    obtain ⟨j,h⟩ := (hq z).mp mz
    exact ⟨max l j,le_max_left _ _,h _ (le_max_right _ _)⟩
  exact ⟨s,(le 0).1,fun i => (dom i).trans (act i),le,fun i d => tail i ((dom i).mp d)⟩

theorem ExactFusion.read (fus : ExactFusion D₀ f s) [Countable V.obj]
    (gen : Generic D₀.order G₀) (gs : s ∈ G₀) (mi : V.mem i J) (di : Dom V.toSets s i) :
    ∀ z, (prefix_generic gen mi).mem z ((prefix_generic gen mi).name (V.app s i)) ↔
      CellTail D₀ f i (prefix_generic gen mi) z :=
  (fus.exactAt i di _ (prefix_generic gen mi) (fun n _ pr =>
    prefix_in gen mi (gen.weaker _ gs _ (fus.below n)) pr)).2

end
end IU11121.Spectra.FreshRows

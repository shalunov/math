import IU11121RowsRunRanges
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

def CellAgreement (d : MeasuredIteration V Z J) (f h : V.obj) :=
  ∀ i, V.mem i J → RunDomain V f i → RunDomain V h i →
    ∀ G (g : Generic (d.stages i).forcing G), OnRun V f i G → OnRun V h i G →
      ∀ x, CellTail d f i g x → CellOften d h i g x

theorem IterationRun.joint (run : IterationRun D₀ book f) (other : IterationRun D₀ book h)
    (ag : CellAgreement D₀ f h) (mi : V.mem i J)
    (present : RunDomain V f i ∨ RunDomain V h i)
    (gen : Generic (D₀.stages i).forcing G₀) (a : OnRun V f i G₀) (b : OnRun V h i G₀) :
    ∃ q, gen.mem q (gen.name (D₀.stages i).carrier) ∧
      (∀ x, gen.mem x q → RunDomain V f i → CellOften D₀ f i gen x) ∧
      (∀ x, gen.mem x q → RunDomain V h i → CellOften D₀ h i gen x) := by
  have freq {r : V.obj} (x : gen.Domain) (t : CellTail D₀ r i gen x) : CellOften D₀ r i gen x := by
    obtain ⟨k,u⟩ := t
    exact fun l => ⟨max l k,le_max_left _ _,u _ (le_max_right _ _)⟩
  by_cases d : RunDomain V f i
  · obtain ⟨q,mq,t⟩ := run.eventual_coordinate mi d gen a
    exact ⟨q,mq,fun x m _ => freq x (t x m),fun x m p => ag i mi d p _ gen a b x (t x m)⟩
  obtain ⟨q,mq,t⟩ := other.eventual_coordinate mi (present.resolve_left d) gen b
  exact ⟨q,mq,fun _ _ p => (d p).elim,fun x m _ => freq x (t x m)⟩

theorem IterationRun.compatible [Countable V.obj]
    (run : IterationRun D₀ book f) (other : IterationRun D₀ book h)
    (ag : CellAgreement D₀ f h) :
    ∃ s, (∀ n : Iℕ V, Forcing.Refines D₀.order s (V.app f n.val)) ∧
      ∀ n : Iℕ V, Forcing.Refines D₀.order s (V.app h n.val) := by
  obtain ⟨F,mf,rf⟩ := run.range
  obtain ⟨H,mh,rh⟩ := other.range
  obtain ⟨U,mu,u⟩ := countable_pair_union mf mh
  have all (p) : V.mem p U ↔ (∃ n : Iℕ V, p = V.app f n.val) ∨
      (∃ n : Iℕ V, p = V.app h n.val) := by rw [u,rf,rh]
  have left (n : Iℕ V) := (all _).mpr (.inl ⟨n,rfl⟩)
  have right (n : Iℕ V) := (all _).mpr (.inr ⟨n,rfl⟩)
  have good (p) (m : V.mem p U) : D₀.order.valid p := by
    rcases (all _).mp m with ⟨n,rfl⟩|⟨n,rfl⟩
    · exact run.2.1 n
    exact other.2.1 n
  suffices rows : ∀ i, V.mem i J → (∃ p, V.mem p U ∧ Dom V.toSets p i) →
      ∀ G (g : Generic (D₀.stages i).forcing G), HasPrefixes V U i G →
        ∃ x, CommonAt D₀ U i g x by
    obtain ⟨s,_,b⟩ := countable_lower D₀ mu good rows
    exact ⟨s,fun n => b _ (left n),fun n => b _ (right n)⟩
  rintro i mi ⟨p,mp,dp⟩ G gen pref
  have present : RunDomain V f i ∨ RunDomain V h i := by
    rcases (all _).mp mp with ⟨n,rfl⟩|⟨n,rfl⟩
    · exact .inl ⟨n,dp⟩
    exact .inr ⟨n,dp⟩
  have a : OnRun V f i G := fun n => pref _ (left n)
  have b : OnRun V h i G := fun n => pref _ (right n)
  obtain ⟨q,mq,t,v⟩ := run.joint other ag mi present gen a b
  refine ⟨q,mq,?_⟩
  intro w x m wx
  have sw : Supported V J w := (good w m).1.1
  rw [← sw.eval wx]
  rcases (all _).mp m with ⟨n,rfl⟩|⟨n,rfl⟩
  · exact run.frequently_below mi gen a mq (fun z l => t z l ⟨n,x,wx⟩) n ⟨x,wx⟩
  exact other.frequently_below mi gen b mq (fun z l => v z l ⟨n,x,wx⟩) n ⟨x,wx⟩

end
end IU11121.Spectra.FreshRows

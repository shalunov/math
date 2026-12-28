import IU11121RowsRequestChoice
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

def TailName (V : ZFCModel.{0}) (c e a b u p k R n : V.obj) :=
  CompactName V c a n ∧ stageAccept V e u n a ∧
    (∀ x, V.atPair p k x → stageBelow V e u n x b) ∧
    ∀ v x, V.atPair R v x → stageBelow V e v n x b

theorem tailNameD (V : ZFCModel.{0}) (c e a b u p k R n : Nat) :
    V.D (fun z => TailName V (z c) (z e) (z a) (z b) (z u) (z p) (z k) (z R) (z n)) := by
  unfold TailName
  repeat' first | apply compactD | apply dAccept | apply dBelow | apply D.atPair |
    apply D.imp | apply D.every | apply D.both

def TailRow (V : ZFCModel.{0}) : GroundRelation V :=
  fun z k n => ∃ H S c e a b R u,
    V.atPair (z 0) k (stageRecord V H S c e a b) ∧
    Requests V (z 1) (z 2) e k (z 3) R ∧ Forcing.Prefix V.toSets (z 4) k u ∧
    TailName V c e a b u (z 4) k R n

theorem tailRowD (V : ZFCModel.{0}) : InternallyCodedRelation V (TailRow V) := by
  intro ι k n
  unfold TailRow
  repeat' first | apply recordPairD | apply requestsD | apply tailNameD | apply prefixD |
    apply D.both | apply D.some

def tailEnv (d : MeasuredIteration V Z J) (E j f p : V.obj) :=
  push d.history (push E (push j (push f (V.env p))))

theorem tail_row [Countable V.obj] (d : MeasuredIteration V Z J)
    (mj : V.mem j J) (mk : V.mem k J) (sub : V.sub j k)
    (P : Presentation (d.stages j).forcing)
    (mf : V.Map f A B) (anti : ApartConditions V P.edges A)
    (hp : d.order.valid p) (le : ∀ w, V.mem w B → Forcing.Refines d.order w p) :
    ∃ n, TailRow V (tailEnv d P.edges j f p) k n := by
  obtain ⟨H,S,c,e,a,b,row⟩ := d.run.records _ mk
  obtain ⟨Q,read⟩ := d.read _ mk
  obtain ⟨rfl,rfl,rfl,rfl⟩ := read _ _ _ _ _ _ row
  obtain ⟨u,pre⟩ := prefix_exists V p k
  have val (w) (m : V.mem w B) := (le _ m).1
  obtain ⟨R,req⟩ := requests_exist d Q mf val j P.edges
  have ok (v x) (m : V.atPair R v x) := requested_action d mk Q mf le pre req m
  obtain ⟨n,cmp,valid,hit⟩ := choose_default Q
    (fun _ g ug => available_action d mk hp pre g ug) ok
    (fun _ _ _ _ _ => compatible_request d mj mk sub P Q mf anti val req)
  have vu := (valid_prefix hp.1 mk pre).1
  refine ⟨n,H,S,_,_,_,_,R,u,row,req,pre,cmp,
    (accepts_iff Q vu).mpr (fun G g m => (valid G g m).1),?_,?_⟩
  · intro x px
    have sp : Supported V J p := hp.1.1
    rw [← sp.eval px]
    exact (below_iff Q vu).mpr (fun G g m => (valid G g m).2 ⟨_,px⟩)
  intro v x m
  refine (below_iff Q (ok v x m).1.1).mpr ?_
  intro G g vg
  rw [hit _ _ m G g vg]
  exact (d.stages k).reflexive _ g _ ((ok v x m).2 G g vg).1

end
end IU11121.Spectra.FreshRows

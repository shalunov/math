import WeftDrawnOpen
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {P₀ Q₁ : V.obj → Prop} {Φ : V.obj → V.obj → Prop}

theorem drawn_mem (_a : Panel V N S) (h : V.mem B S) :
    drawn V S (fun x => V.mem x B) := ⟨_,h,fun _ _ => Iff.rfl⟩

theorem mem_drawn (a : Panel V N S) (b : V.sub B (C V))
    (h : drawn V S (fun x => V.mem x B)) : V.mem B S := by
  obtain ⟨A,p,q⟩ := h
  have y := ((a.pool _).mp p).1
  exact (V.laws.ext A B fun x => ⟨fun z => (q _ (y _ z)).mp z,fun z => (q _ (b _ z)).mpr z⟩) ▸ p

theorem panel_sigma (a : Panel V N S) : SigmaC V S := by
  have e {A} (v : V.mem A S) := ((a.pool _).mp v).1
  refine ⟨fun _ v => (V.laws.power_spec _ _).mpr (e v),
    fun _ h => mem_drawn a h.1 (drawn_open a h),?_,?_,?_⟩
  · intro A B p q
    exact mem_drawn a (fun _ h => ((q _).mp h).1)
      (drawn_congr (drawn_neg a (drawn_mem a p)) fun _ i => ((q _).trans (and_iff_right i)).symm)
  · intro A B F p q h
    exact mem_drawn a (fun _ j => e p _ ((h _).mp j).1)
      (drawn_congr (drawn_and a (drawn_mem a p) (drawn_mem a q)) fun _ _ => (h _).symm)
  intro F U p q
  obtain ⟨T,w⟩ := V.relate V.omega (C V) (V.env F)
    (fun s => ∃ B, V.atPair (s 2) (s 0) B ∧ V.mem (s 1) B) (by int16410)
  change V.Rel V.omega (C V) T (fun i x => ∃ B, V.atPair F i B ∧ V.mem x B) at w
  have v : V.Rel V.omega (C V) T (fun i x => V.mem x (V.app F i)) :=
    ⟨w.1,fun _ x b c => (w.2 _ _ b c).trans
      ⟨fun ⟨_,z,h⟩ => Eq.mpr (congrArg (V.mem x) (map_at p.1 z)) h,fun h => ⟨_,(p.1.2 _ b).2,h⟩⟩⟩
  refine mem_drawn a ?_ (drawn_congr
    (drawn_some a (refl_bound V _) v fun i m => drawn_mem a (p.2 i m)) fun _ _ => (q _).symm)
  intro x m
  obtain ⟨i,h,t⟩ := (q _).mp m
  exact e (p.2 _ h) _ t

end IU13B2.Dyadic.InternalTree.Loom

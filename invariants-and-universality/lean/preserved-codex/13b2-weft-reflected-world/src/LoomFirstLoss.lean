import LoomRegular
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

variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}

theorem first_loss (M : Presentation O) (h : Generic O G)
    (m : V.Map f S P) (j : V.mem i S) (n : V.app f i ∉ G) :
    ∃ x, V.mem x S ∧ V.app f x ∉ G ∧ ∀ y, V.mem y x → V.mem y S → V.app f y ∈ G := by
  let E := extension M h
  let e := checkInclusion M h
  let H := filterObj M h
  obtain ⟨B,b⟩ := E.cut (e.j S) (push (e.j f) (E.env H))
    (fun s => ∃ y, E.atPair (s 1) (s 0) y ∧ ¬ E.mem y (s 2)) (by int16410)
  have eq (x) (u : V.mem x S) : E.mem (e.j x) B ↔ V.app f x ∉ G := by
    rw [b,and_iff_right ((e.mem _ _).mpr u)]
    have k := (e.graph _ _ _).mpr (m.2 _ u).2
    have t : E.mem (e.j (V.app f x)) H ↔ V.app f x ∈ G := in_filter M h _
    constructor
    · rintro ⟨y,p,z⟩
      have g := lift_map e m
      exact fun i => z (((map_at g k).symm.trans (map_at g p)) ▸ t.mpr i)
    exact fun no => ⟨_,k,mt t.mp no⟩
  obtain ⟨x,v,d⟩ := E.laws.foundation B
    (fun s => E.laws.empty_spec _ (s ▸ (eq _ j).mpr n))
  obtain ⟨y,q,rfl⟩ := (e.members _ _).mp ((b x).mp v).1
  exact ⟨_,q,(eq _ q).mp v,fun _ k l =>
    Classical.byContradiction fun n => d _ ((e.mem _ _).mpr k) ((eq _ l).mpr n)⟩

theorem cut_rows (it : Iteration V P L T D₀) (m : V.mem p P) :
    ∃ S f, Count V S ∧ (∀ i, V.mem i S ↔ support V p i) ∧
      V.Map f S P ∧ ∀ i, V.mem i S → Bank13B2.Prefix V p (V.succ i) (V.app f i) := by
  obtain ⟨S,c,v,b⟩ := it.supports _ m
  obtain ⟨_,t⟩ := V.relate S P (V.env p)
    (fun s => ∃ j, j = V.succ (s 0) ∧ Bank13B2.Prefix V (s 2) j (s 1))
    (by unfold Bank13B2.Prefix; sets16410)
  change V.Rel S P _ (fun i x => ∃ j, j = V.succ i ∧ Bank13B2.Prefix V p j x) at t
  obtain ⟨f,k,h⟩ := select t (by
    intro i z
    obtain ⟨_,w⟩ := prefix_exists V p (V.succ i)
    exact ⟨_,(it.projections.restrict _ (next_coord (v _ z)) _ _ m w).1,_,rfl,w⟩)
  refine ⟨_,_,c,fun i => (b i).symm,k,?_⟩
  intro i j
  obtain ⟨_,rfl,y⟩ := h i j
  exact y

end IU13B2.Dyadic.InternalTree.Loom

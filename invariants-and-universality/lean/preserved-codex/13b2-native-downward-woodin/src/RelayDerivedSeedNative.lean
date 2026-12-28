import IU13BEmbPairs
import RelayWoodinCollapseMovesNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000

open IU16410 IU16410.ZFCModel IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {X Y j D z : V.obj}

def SeedSection (V : ZFCModel.{0}) (j D z F : V.obj) : Prop :=
  ∀ A, V.mem A F ↔ V.sub A D ∧ V.mem z (V.app j A)

theorem derived_seed_section (e : Elementary V X Y j) (tr : V.isTrans X)
    (P : V.mem (V.power D) X) : ∃ F, SeedSection V j D z F := by
  obtain ⟨F,f⟩ := V.cut (V.power D) (push j (V.env z))
    (fun s => ∃ u, V.atPair (s 1) (s 0) u ∧ V.mem (s 2) u)
    (by sets16410)
  refine ⟨F,fun A => (f _).trans ?_⟩
  change (V.mem A (V.power D) ∧ ∃ u, V.atPair j A u ∧ V.mem z u) ↔
    V.sub A D ∧ V.mem z (V.app j A)
  rw [V.laws.power_spec]
  refine and_congr_right fun q => ⟨?_,?_⟩
  · rintro ⟨u,c,zu⟩
    exact (map_at e.1 c).symm ▸ zu
  · intro m
    exact ⟨_,(e.1.2 _ (tr _ P _ ((V.laws.power_spec _ _).mpr q))).2,m⟩

private theorem emb_intersection_at (e : Elementary V X Y j) {A B C : V.obj}
    (aX : V.mem A X) (bX : V.mem B X) (cX : V.mem C X)
    (h : ∀ u, V.mem u C ↔ V.mem u A ∧ V.mem u B) (zy : V.mem z Y) :
    V.mem z (V.app j C) ↔ V.mem z (V.app j A) ∧ V.mem z (V.app j B) := by
  have q := e.transfer3 (((Emb.member V 3 2).iff
    ((Emb.member V 3 0).and (Emb.member V 3 1))).all 3) aX bX cX
  change (∀ u, V.mem u X → (V.mem u C ↔ V.mem u A ∧ V.mem u B)) ↔
    (∀ u, V.mem u Y → (V.mem u (V.app j C) ↔ V.mem u (V.app j A) ∧ V.mem u (V.app j B))) at q
  exact q.mp (fun u _ => h u) _ zy

private theorem emb_difference_at (e : Elementary V X Y j) {A B C : V.obj}
    (aX : V.mem A X) (bX : V.mem B X) (cX : V.mem C X)
    (h : ∀ u, V.mem u C ↔ V.mem u A ∧ ¬V.mem u B) (zy : V.mem z Y) :
    V.mem z (V.app j C) ↔ V.mem z (V.app j A) ∧ ¬V.mem z (V.app j B) := by
  have q := e.transfer3 (((Emb.member V 3 2).iff
    ((Emb.member V 3 0).and (Emb.member V 3 1).neg)).all 3) aX bX cX
  change (∀ u, V.mem u X → (V.mem u C ↔ V.mem u A ∧ ¬V.mem u B)) ↔
    (∀ u, V.mem u Y → (V.mem u (V.app j C) ↔ V.mem u (V.app j A) ∧ ¬V.mem u (V.app j B))) at q
  exact q.mp (fun u _ => h u) _ zy

/-- The actual derived finite ultrafilter section on the entire
ground power set for a seed in the image domain. No completeness,
full extender normalization or iteration is claimed here. -/
theorem derived_seed_finite (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (P : V.mem (V.power D) X) (seed : V.mem z (V.app j D)) :
    ∃ F, SeedSection V j D z F ∧ V.mem D F ∧ ¬V.mem V.empty F ∧
      (∀ A B, V.mem A F → V.sub A B → V.sub B D → V.mem B F) ∧
      (∀ A B C, V.mem A F → V.mem B F →
        (∀ u, V.mem u C ↔ V.mem u A ∧ V.mem u B) → V.mem C F) ∧
      (∀ A C, V.sub A D → (∀ u, V.mem u C ↔ V.mem u D ∧ ¬V.mem u A) →
        (V.mem C F ↔ ¬V.mem A F)) := by
  obtain ⟨F,f⟩ := derived_seed_section (z := z) e tx P
  have member (A) (h : V.sub A D) := tx _ P _ ((V.laws.power_spec _ _).mpr h)
  have dX := member D (fun _ t => t)
  have zy := ty _ (e.1.2 _ dX).1 _ seed
  refine ⟨F,f,(f _).mpr ⟨fun _ a => a,seed⟩,?_ ,?_ ,?_ ,?_⟩
  · intro u
    have sub : V.sub V.empty D := fun _ a => (V.laws.empty_spec _ a).elim
    have diff : ∀ u, V.mem u V.empty ↔ V.mem u D ∧ ¬V.mem u D :=
      fun u => iff_of_false (V.laws.empty_spec _) (fun c => c.2 c.1)
    exact ((emb_difference_at e dX dX (member _ sub) diff zy).mp ((f _).mp u).2).2 seed
  · intro A B a ab bd
    have q := (f _).mp a
    exact (f _).mpr ⟨bd,((e.sub_iff tx ty (member _ q.1) (member _ bd)).mpr ab) _ q.2⟩
  · intro A B C a b h
    obtain ⟨ad,az⟩ := (f _).mp a
    obtain ⟨bd,bz⟩ := (f _).mp b
    have cd : V.sub C D := fun u c => ad _ ((h _).mp c).1
    exact (f _).mpr ⟨cd,(emb_intersection_at e (member _ ad) (member _ bd) (member _ cd) h zy).mpr ⟨az,bz⟩⟩
  · intro A C ad h
    have cd : V.sub C D := fun _ t => ((h _).mp t).1
    exact (f _).trans ((and_iff_right cd).trans
      ((emb_difference_at e dX (member _ ad) (member _ cd) h zy).trans
        ((and_iff_right seed).trans (not_congr ((f _).trans (and_iff_right ad))).symm)))

end IU13B2.Dyadic.InternalTree.Loom

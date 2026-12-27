import P223Domain
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Project
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
variable {p e L T R q : M.obj}

/-- Compose the independent sampling addresses in the internal model.
The raw source need not have the original index type. -/
theorem compose_copies {z : M.obj → M.obj} (d : Into M I L z) (hq : Emb M L q) :
    ∃ p, Emb M I p ∧ ∀ (n : N M) t,
      sel M I (copy M L q n t) z = copy M I p n t := by
  let f := fun i => read M q (z i)
  have u : V (base M) f := (V.const q).rd d.1
  let p := array M I f
  have h (i) (hi : M.mem i I) : read M p i = read M q (z i) := array_read (array_spec u) hi
  refine ⟨p,⟨fun i hi => by rw [h _ hi]; exact hq.1 _ (d.2.1 i hi),?_⟩,?_⟩
  · intro i j hi hj b
    rw [h i hi,h j hj] at b
    exact d.2.2 _ _ hi hj (hq.2 _ _ (d.2.1 i hi) (d.2.1 j hj) b)
  intro n t
  apply rows_eq (sel_rows d.1 _) (sel_rows (vaddr _ _ _) _)
  intro i hi
  unfold copy
  rw [sel_at d.1 _ hi,sel_at (vaddr _ _ _) _ (d.2.1 _ hi),sel_at (vaddr _ _ _) _ hi]
  unfold addr slot
  rw [h i hi]

def PresentsExcept (M : Model.{u}) (I J a H L R U : M.obj) (z : M.obj → M.obj) :=
  ∀ j, M.mem j J → ¬M.mem j U → Typical M L (fun t =>
    Raw M (read M R j) t = Output M I a (read M H j) (sel M I t z))

/-- Equality on all coded events after a change of source, arbitrary
choices of representatives on it, and any internally finite set of
unrelated lifts. This uses a single joint test, not a cylinder limit. -/
theorem alternate_source (ad : AD M) (f : Family M I J H)
    (u : JointLaw M I J a H) (h : Head M J U) (l : Lift M I J a H L R)
    {z : M.obj → M.obj} (d : Into M I L z) (r : PresentsExcept M I J a H L R U z)
    (hq : Emb M L q) (he : Emb M J e) :
    law M I J a H = Path.rawLaw M J L R q e := by
  obtain ⟨p,hp,v⟩ := compose_copies d hq
  apply (Path.joint_eq f).mp
  intro B
  refine ((u p e hp he B).trans
    (finite_switch (sections_of_ad M ad) f l hp hq he h B)).trans ?_
  let P := fun j t => entry M I a H L R p q e U t j =
    Raw M (read M R j) (copy M L q (slot M e j) t)
  have k : Typical M M.omega (fun t => ∀ j, M.mem j J → P j t) := by
    apply simultaneous_of_ad ad (countable_omega M) (J:=J) ⟨e,he⟩ P
    · unfold P entry Output Raw slot; cp223
    intro j hj
    by_cases n : M.mem j U
    · exact typical_all fun _ _ => ite_eq_left n
    apply (pull (into_copy hq (slot M e j)) (r _ hj n)).imp
    intro t _ b
    unfold P entry
    rw [ite_eq_right n,← v]
    exact b.symm
  apply eq_rates
  exact k.imp fun _ _ b => iff_of_eq (congrArg (fun w => M.mem w B)
    (array_eq (array_spec (entry_code _ _ _ _ _ _ _ _ _ _ _)) (rawSpec _ _ _ _ _ _ _) b))

open IU223FO.Path

/-- Simultaneous raw representatives actually exist for every embedding,
and independent sampling of them realizes the law of disjoint factors. -/
theorem independent_realization (ad : AD M) (c : CountableIn M I)
    (f : Family M I J H) (s : Factors M I J a H S₀) (z : Apart M J S₀)
    (hp : Emb M I p) (he : Emb M J e) :
    ∃ G, Selector M I J p e a H G ∧ Realization M I J p a H (samplers M J e G) ∧
      Lift M I J a H M.omega (samplers M J e G) ∧
      ∀ q e', Emb M M.omega q → Emb M J e' →
        law M I J a H = rawLaw M J M.omega (samplers M J e G) q e' := by
  obtain ⟨G,g,r,l⟩ := raw_exists ad (sections_of_ad M ad) (tape_source supplied_sample ad) f hp he a
  refine ⟨G,g,r,l,fun _ _ hq he' => alternate_source ad f (apart_samples ad c f s z).1
    (U:=M.empty) ⟨fun _ m => (M.empty_spec _ m).elim,empty_fin _⟩ l (gather hp) ?_ hq he'⟩
  exact fun j hj _ => r.imp fun _ _ b => b j hj

end IU223FO.Project

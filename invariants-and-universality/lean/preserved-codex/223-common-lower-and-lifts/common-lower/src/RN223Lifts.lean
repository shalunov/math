import RN223Finite
open IU16410 IU823FO.Machine IU222FO
open IU823FO hiding row
noncomputable section
namespace IU223FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U : M.obj}
variable {p q e L R B : M.obj}

theorem d_hybrid {u t : Γ → M.obj} (du : V A u) (dt : V A t)
    (I J a H L R p q e : M.obj) :
    V A (fun x => hybrid M I J a H L R p q e (u x) (t x)) := by
  apply V.pick (r:=fun x => ArrayOf M J
    (entry M I a H L R p q e (u x) (t x))) (V.const _)
  unfold ArrayOf entry Raw Output slot
  cp223

def rawVector (M : Model.{u}) (J L R q e t : M.obj) :=
  array M J (fun j => Raw M (read M R j) (copy M L q (slot M e j) t))

theorem rawSpec (M : Model.{u}) (J L R q e t : M.obj) :
    ArrayOf M J (fun j => Raw M (read M R j) (copy M L q (slot M e j) t))
      (rawVector M J L R q e t) :=
  array_spec (by unfold Raw slot; cp223)

/-- The event can see all coordinates, even if only a finite part changes. -/
theorem finite_switch (sec : Sections M) (f : Family M I J H)
    (lift : Lift M I J a H L R) (hp : Emb M I p) (hq : Emb M L q) (he : Emb M J e)
    (h : Head M J U) (B : M.obj) :
    Typical M M.omega (fun t => M.mem (product M I J a H p e t) B) ↔
    Typical M M.omega (fun t => M.mem (hybrid M I J a H L R p q e U t) B) := by
  let P := fun V => Typical M M.omega (fun t => M.mem (hybrid M I J a H L R p q e V t) B)
  have z : P M.empty ↔ P U :=
    finite_induction h.2 (fun V => P M.empty ↔ P V)
      (by unfold P; repeat' first | with_reducible apply d_hybrid | cp223step)
      Iff.rfl (fun V _ k _ hj => k.trans (insert_law sec f lift hp hq he (h.1 _ hj) V B))
  refine Iff.trans (typical_congr ?_) z
  intro t _
  apply iff_of_eq
  apply congrArg (fun x => M.mem x B)
  apply array_eq (product_spec _ _ _ _ _ _ _ _) (array_spec (entry_code _ _ _ _ _ _ _ _ _ _ _))
  intro j _
  rw [entry,ite_eq_right (M.empty_spec _)]

theorem finite_lifts (sec : Sections M) (f : Family M I J H)
    (lift : Lift M I J a H L R) (hp : Emb M I p) (hq : Emb M L q) (he : Emb M J e)
    (h : FiniteIn M J) (B : M.obj) :
    Typical M M.omega (fun t => M.mem (product M I J a H p e t) B) ↔
    Typical M M.omega (fun t => M.mem (rawVector M J L R q e t) B) := by
  apply (finite_switch sec f lift hp hq he ⟨fun _ m => m,h⟩ B).trans
  apply typical_congr
  intro t _
  apply iff_of_eq
  apply congrArg (fun x => M.mem x B)
  apply array_eq (array_spec (entry_code _ _ _ _ _ _ _ _ _ _ _)) (rawSpec _ _ _ _ _ _ _)
  intro j hj
  rw [entry,ite_eq_left hj]

def Presents (M : Model.{u}) (I J a H R : M.obj) :=
  ∀ j, M.mem j J → Typical M I (fun r => Raw M (read M R j) r = Output M I a (read M H j) r)

theorem all_presentations (ad : AD M) (hp : Emb M I p) (he : Emb M J e)
    (r : Presents M I J a H R) (B : M.obj) :
    Typical M M.omega (fun t => M.mem (product M I J a H p e t) B) ↔
    Typical M M.omega (fun t => M.mem (rawVector M J I R p e t) B) := by
  let P := fun j t => Raw M (read M R j) (copy M I p (slot M e j) t) =
    Output M I a (read M H j) (copy M I p (slot M e j) t)
  have dp : D (base M).up (fun z => P z.1 z.2) := by unfold P Raw Output slot; cp223
  have u := simultaneous_of_ad ad (countable_omega M) (J:=J) ⟨e,he⟩ P dp
    (fun j hj => pull (into_copy hp (slot M e j)) (r _ hj))
  apply eq_rates
  apply u.imp
  intro t _ h
  exact iff_of_eq (congrArg (fun x => M.mem x B)
    (array_eq (rawSpec _ _ _ _ _ _ _) (product_spec _ _ _ _ _ _ _ _) h).symm)

end IU223FO

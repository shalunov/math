import RN223Pair

/-! Recombine all output supports by a single internal injection into
the independent copies. Every degree-vector event is transported at once. -/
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
variable {S₀ p q : M.obj}

def Apart (M : Model.{u}) (J S₀ : M.obj) :=
  ∀ j k, M.mem j J → M.mem k J → j ≠ k → Disjoint M (read M S₀ j) (read M S₀ k)

def Pairwise (M : Model.{u}) (I J a H : M.obj) :=
  ∀ j k, M.mem j J → M.mem k J → j ≠ k → PairLaw M I a (read M H j) (read M H k)

theorem pairwise_iff (ad : AD M) (sec : Sections M) (c : CountableIn M I)
    (h : Family M I J H) (s : Supports M I J a H S₀) :
    Pairwise M I J a H ↔ Apart M J S₀ := by
  have e (j k) (hj : M.mem j J) (hk : M.mem k J) :=
    pair_iff ad sec c (h _ hj) (h _ hk) (s.2 j hj) (s.2 k hk)
  exact ⟨fun t j k u v n => (e j k u v).mp (t j k u v n),
    fun t j k u v n => (e j k u v).mpr (t j k u v n)⟩

def owner (M : Model.{u}) (J S₀ i : M.obj) :=
  pick M.empty (fun j => M.mem j J ∧ M.mem i (read M S₀ j))

theorem d_owner {s k i : Γ → M.obj} (u : V A k) (w : V A s) (z : V A i) :
    V A (fun t => owner M (k t) (s t) (i t)) := by
  apply V.pick (r:=fun t j => M.mem j (k t) ∧ M.mem (i t) (read M (s t) j)) (V.const _)
  fo

theorem owner_eq (d : Apart M J S₀) (hj : M.mem j J) (hi : M.mem i (read M S₀ j)) :
    owner M J S₀ i = j := by
  apply pick_spec (p:=fun k => M.mem k J ∧ M.mem i (read M S₀ k)) ⟨hj,hi⟩
  exact fun k h => byContradiction fun n => d k j h.1 hj n i h.2 hi

def scatter (M : Model.{u}) (J S₀ p q i : M.obj) :=
  addr M p (slot M q (owner M J S₀ i)) i

theorem d_scatter {l s p q i : Γ → M.obj}
    (u : V A l) (w : V A s) (b : V A p) (c : V A q) (z : V A i) :
    V A (fun t => scatter M (l t) (s t) (p t) (q t) (i t)) := by
  unfold scatter addr slot
  apply Num.v
  repeat' first | with_reducible apply d_owner | fo5

theorem inject (hp : Emb M I p) (J S₀ q : M.obj) :
    Into M I M.omega (scatter M J S₀ p q) :=
  ⟨d_scatter (V.const _) (V.const _) (V.const _) (V.const _) (V.root _),
    fun _ _ => N.ok _,fun _ _ hi hj e => slot_inj hp hi hj (cp_inj (N.ext e)).2⟩

def product (M : Model.{u}) (I J a H p q t : M.obj) :=
  array M J (fun j => Output M I a (read M H j) (copy M I p (slot M q j) t))

def JointLaw (M : Model.{u}) (I J a H : M.obj) :=
  ∀ p q, Emb M I p → Emb M J q → ∀ b,
    Typical M I (fun r => M.mem (vector M I J a H r) b) ↔
    Typical M M.omega (fun t => M.mem (product M I J a H p q t) b)

theorem product_spec (M : Model.{u}) (I J a H p q t : M.obj) :
    ArrayOf M J (fun j => Output M I a (read M H j) (copy M I p (slot M q j) t))
      (product M I J a H p q t) :=
  array_spec (by unfold Output slot; cp223)

theorem assembled (ad : AD M) (hp : Emb M I p) (hq : Emb M J q)
    (s : Supports M I J a H S₀) (d : Apart M J S₀) :
    Typical M M.omega (fun t =>
      vector M I J a H (sel M I t (scatter M J S₀ p q)) = product M I J a H p q t) := by
  have k := inject hp J S₀ q
  let P := fun j t => Output M I a (read M H j) (sel M I t (scatter M J S₀ p q)) =
    Output M I a (read M H j) (copy M I p (slot M q j) t)
  have dp : D (base M).up (fun z => P z.1 z.2) := by
    unfold P Output slot
    repeat' first | with_reducible apply d_sel | with_reducible apply d_scatter | cp223step
  apply (simultaneous_of_ad ad (countable_omega M) (J:=J) ⟨q,hq⟩ P dp ?_).imp
  · intro t _ h
    apply array_eq (array_spec (f:=fun j => Output M I a (read M H j)
      (sel M I t (scatter M J S₀ p q))) (by unfold Output; cp223)) (product_spec _ _ _ _ _ _ _ _)
    exact h
  intro j hj
  apply cohere (s.2 _ hj) k (into_copy hp (slot M q j))
  intro i hi
  unfold scatter
  rw [owner_eq d hj hi]

theorem joint_of_apart (ad : AD M) (sec : Sections M)
    (s : Supports M I J a H S₀) (d : Apart M J S₀) : JointLaw M I J a H := by
  intro p q hp hq b
  have code : D (base M) (fun t =>
      M.mem (vector M I J a H (sel M I t (scatter M J S₀ p q))) b) := by
    repeat' first | with_reducible apply d_sel | with_reducible apply d_scatter | cp223step
  apply Iff.trans (pull_iff sec (countable_omega M) (inject hp J S₀ q)
    (P:=fun t => M.mem (vector M I J a H t) b) code).symm
  exact eq_rates ((assembled ad hp hq s d).imp fun _ _ e =>
    iff_of_eq (congrArg (fun x => M.mem x b) e))

theorem pairwise_joint (ad : AD M) (sec : Sections M) (c : CountableIn M I)
    (h : Family M I J H) (s : Supports M I J a H S₀) (w : Pairwise M I J a H) :
    JointLaw M I J a H :=
  joint_of_apart ad sec s ((pairwise_iff ad sec c h s).mp w)

end IU223FO

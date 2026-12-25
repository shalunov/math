import PID.Thread
import PID.SmithCompactness

/-! Read each output in all stages, clip exactly at the cyclic relations,
extend on the whole input stage, then descend and retract. -/
namespace PIDVariant
noncomputable section
open scoped Classical
universe u
variable {R Y : Type u} [CommRing R] {r : ℕ}

abbrev Raw (R Y : Type u) [CommRing R] (r : ℕ) := (Fin r → Y) → Big R Y

def clip (b : Raw R Y r) (z : Fin r → Y × R) : Big R Y :=
  let w := b (fun i => (z i).1)
  if ∀ i, (z i).2 • w = 0 then w else 0

theorem clip_kill (b : Raw R Y r) (z : Fin r → Y × R) (i : Fin r) :
    (z i).2 • clip b z = 0 := by
  simp only [clip]
  split_ifs with h
  · exact h i
  · exact smul_zero _

def onBank (b : Raw R Y r) :
    MultilinearMap R (fun _ : Fin r => Bank R Y) (Big R Y) :=
  (finite_multicyclic_extend r (fun _ => Y × R) (fun _ => Prod.snd)
    (clip b) (clip_kill b)).choose

theorem onBank_gen (b : Raw R Y r) (z : Fin r → Y × R) :
    onBank b (fun i => gen Prod.snd (z i)) = clip b z :=
  (finite_multicyclic_extend r (fun _ => Y × R) (fun _ => Prod.snd)
    (clip b) (clip_kill b)).choose_spec z

theorem match_cyclic (b : Raw R Y r) {I : Fin r → Type u} (d : ∀ i, I i → R)
    (e : ∀ i, I i → Y) (g : MultilinearMap R (MultiCyclicAxes d) (Big R Y))
    (h : ∀ j : ∀ i, I i, b (fun i => e i (j i)) = g (multicyclicGenerator d j)) :
    (onBank b).compLinearMap (fun i => includeSum (d i) (e i)) = g := by
  apply finite_multicyclic_ext r I d
  intro j
  let z (i : Fin r) := (e i (j i),d i (j i))
  have hk (i : Fin r) : (z i).2 • b (fun k => (z k).1) = 0 := by
    let v := multicyclicGenerator d j
    have H := g.map_update_smul v i (d i (j i)) (v i)
    rw [show d i (j i) • v i = 0 from multicyclicGenerator_annihilated d j i,
      g.map_update_zero,Function.update_eq_self] at H
    change d i (j i) • b (fun k => e k (j k)) = 0
    rw [h]
    exact H.symm
  have he : (fun i => includeSum (d i) (e i) (multicyclicGenerator d j i)) =
      fun i => gen Prod.snd (z i) := funext fun i => include_gen (d i) (e i) (j i)
  rw [MultilinearMap.compLinearMap_apply,he,onBank_gen]
  simp only [clip,ite_eq_left hk]
  exact h j

def realize [Countable R] (b : ℕ → Raw R Y r) :
    MultilinearMap R (fun _ : Fin r => Big R Y) (Big R Y) :=
  reducedGlue (reduced_diagonal_retract R (Bank R Y)).choose (fun n => onBank (b n))

theorem realize_matches [Countable R] (b : ℕ → Raw R Y r)
    {A : Fin r → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    (T : ∀ i, Stages R (A i)) (e : ∀ i, Letter R (A i) ↪ Y)
    (g : MultilinearMap R A (Big R Y))
    (h : ∀ n (x : ∀ i, Letter R (A i)), b n (fun i => e i (x i)) = g (fun i => tagVal (x i)))
    (x : ∀ i, A i) :
    realize b (fun i => (T i).embed (e i) (x i)) = g x := by
  let u (i : Fin r) := stageThread (T i).S ((T i).bankMap (e i)) (x i)
  apply reducedGlue_matches _ (reduced_diagonal_retract R (Bank R Y)).choose_spec
    (fun n => onBank (b n)) u
  obtain ⟨N,hN⟩ := finite_eventual_bound (fun i n => x i ∈ (T i).S n)
    (fun i => stage_eventual (T i).S (T i).mono (T i).covers (x i))
  refine ⟨N,fun n hn => ?_⟩
  let v (i : Fin r) : (T i).S n := ⟨x i,hN n hn i⟩
  let d (i : Fin r) := (T i).d n
  let E (i : Fin r) := e i ∘ (T i).tag n
  let w (i : Fin r) := (T i).eqv n (v i)
  have he : (fun i => u i n) = fun i => includeSum (d i) (E i) (w i) :=
    funext fun i => stageThread_in _ _ _ _ (hN n hn i)
  let G := g.compLinearMap (fun i => (T i).toGuest n)
  have hg := match_cyclic (b n) d E G (fun j => h n (fun i => (T i).tag n (j i)))
  have hx : (fun i => (T i).toGuest n (w i)) = x :=
    funext fun i => congrArg (fun z : (T i).S n => z.val) (((T i).eqv n).symm_apply_apply (v i))
  change onBank (b n) (fun i => u i n) = g x
  rw [he]
  exact (DFunLike.congr_fun hg w).trans (congrArg g hx)

#print axioms match_cyclic
#print axioms realize_matches
end
end PIDVariant

import P223Sections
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

def Contract (M : Model.{u}) (I F G i a Y W r : M.obj) :=
  ∀ x : Real M, May M I G a W r x →
    May M I F a Y r x → May M I (erase M F i) a Y r x

/-- The other lower list need only appear on a positive section. The
two independent draws range over the whole complementary array and the
single row. They can project to the same label in their respective sources. -/
theorem contract (ad : AD M) (c : CountableIn M I) (w : OneOutput M I W)
    (f : Head M I F) (hi : M.mem i F) (g : M.sub G I) (n : ¬M.mem i G) (a Y : M.obj) :
    Typical M I (Contract M I F G i a Y W) := by
  have sec := sections_of_ad M ad
  have sub : M.sub (erase M I i) I := fun _ h => ((erase_spec _ _ _ _).mp h).1
  have inc : M.sub G (erase M I i) := fun _ h =>
    (erase_spec _ _ _ _).mpr ⟨g _ h,fun e => n (e ▸ h)⟩
  have part := omitted (f.1 _ hi) (show Complement M I (single M i) (erase M I i) from diff_spec _ _ _)
  apply (section_iff sec c sub part (P:=Contract M I F G i a Y W)
    (by unfold Contract erase single; cp223)).mpr
  apply typical_all
  intro b _
  let Q := fun x t => May M I F a Y (splice M I (erase M I i) b t) x
  let R := fun v t => ∀ x, Cone M x (Output M I a W (splice M I G b v)) →
    Q x t → Positive M (single M i) (Q x)
  have h : Typical M (diff M I G) (fun v => Typical M (single M i) (R v)) :=
    typical_all fun v _ => freeze_cone ad (finite_countable (single_fin M i))
      (w _ (draw_degrees M I a (splice M I G b v))) Q
      (by intro z; unfold Q Positive erase single; cp223)
  have d := two_arrays ad (tail_count c G) (finite_countable (single_fin M i)) R
    (by
      intro Δ B v t hv ht
      unfold R Q Positive Output erase single
      cp223)
    (by unfold R Q Positive Output erase single; cp223)
    (by unfold R Q Positive Output erase single; cp223) h
  apply d.imp
  intro t _ u x e p
  have k : Path.Same M G (splice M I (erase M I i) b t) b :=
    (Path.filled sub b t).sub inc
  obtain ⟨v,_,l,z⟩ := Path.pos_exists (Path.pos_inter e u)
  rw [Path.splice_eq k] at l
  exact decrease sec c f hi b t x (z x l p)

theorem d_contract {l f g i b y w r : Γ → M.obj}
    (hl : V A l) (hf : V A f) (hg : V A g) (hi : V A i) (hb : V A b)
    (hy : V A y) (hw : V A w) (hr : V A r) :
    D A (fun t => Contract M (l t) (f t) (g t) (i t) (b t) (y t) (w t) (r t)) := by
  unfold Contract erase single
  cp223

syntax "pc223step" : tactic
macro_rules
 | `(tactic| pc223step) => `(tactic| first | with_reducible apply d_contract | cp223step)
macro "pc223" : tactic => `(tactic| repeat' pc223step)

def Coherent (M : Model.{u}) (I J a H r : M.obj) :=
  ∀ j, M.mem j J → ∀ k, M.mem k J →
    ∀ F, Head M I F → ∀ G, Head M I G → ∀ i, M.mem i F → ¬ M.mem i G →
      Contract M I F G i a (read M H j) (read M H k) r

theorem all_heads (ad : AD M) (c : CountableIn M I) {P : M.obj → M.obj → Prop}
    (d : D (base M).up (fun t => P t.1 t.2))
    (h : ∀ F, Head M I F → Typical M I (P F)) :
    Typical M I (fun r => ∀ F, Head M I F → P F r) :=
  (simultaneous_of_ad ad c (heads_countable c) P d
    (fun F f => h F ((head_spec _ _ _).mp f))).imp
      fun _ _ u _ hd => u _ ((head_spec _ _ _).mpr hd)

theorem coherent (ad : AD M) (c : CountableIn M I) (q : CountableIn M J)
    (h : Family M I J H) (a : M.obj) :
    Typical M I (Coherent M I J a H) := by
  unfold Coherent
  apply simultaneous_of_ad ad c q
  · pc223
  intro j _
  apply simultaneous_of_ad ad c q
  · pc223
  intro k hk
  apply all_heads ad c
  · pc223
  intro F f
  apply all_heads ad c
  · pc223
  intro G g
  apply simultaneous_of_ad ad c (finite_countable f.2)
  · pc223
  intro i hi
  by_cases e : M.mem i G
  · exact typical_all fun _ _ z => (z e).elim
  exact (contract ad c (h k hk) f hi g.1 e a (read M H j)).imp fun _ _ t _ => t

end IU223FO.Project

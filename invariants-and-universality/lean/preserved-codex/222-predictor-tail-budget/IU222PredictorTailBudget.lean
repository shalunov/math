import IU222PointedBlockPredictor

/-! Internally certified shrinking cylinders give a null error limsup for the
actual pointed finite-block predictor. The numerical tail hypothesis is kept
explicit, and upper hit counts need not be the probability of a nonlocal event. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU222FO.DigitPredictor
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 6200

/-- A finite clopen *upper* envelope for any actual definable tape region. -/
def PrefixHull (P : Real M → Prop) (n : N M) (x : Real M) :=
  slice P n (Cyl x n)

theorem prefixHullR {P : Real M → Prop} (p : Region M P) (n : N M) :
    Region M (PrefixHull P n) :=
  fun x => sliceD p (Num.const n) (cylD x (Num.const n))

theorem prefixHullL (P : Real M → Prop) (n : N M) : Local n (PrefixHull P n) :=
  fun _ _ e h => by unfold PrefixHull at h ⊢; rwa [← cyl_eq e]

theorem prefixHull_count (P : Real M → Prop) (n : N M) :
    size (PrefixHull P n) n = size P n := by
  unfold size
  congr 1
  funext w
  apply propext
  constructor
  · rintro ⟨x,rfl,h⟩
    exact h
  · rintro ⟨x,rfl,h⟩
    exact ⟨x,rfl,x,rfl,h⟩

theorem thin_of_prefix_count {P : Real M → Prop} (p : Region M P)
    (n k : N M) (e : stretch (size P n) k ≤ pow n) : Thin P k := by
  let H := PrefixHull P n
  have d : Region M H := prefixHullR p n
  have l : Local n H := prefixHullL P n
  have b : stretch (size H n) k ≤ pow n := by simpa [H,prefixHull_count] using e
  obtain ⟨T,t⟩ := exact_mask d n
  refine ⟨finiteOpen T,t.legal d l b,fun x hx => (finiteOpen_eq _ _ _).mpr ?_⟩
  exact (t.bans l x).mpr ⟨x,rfl,hx⟩

def Often (F : N M → Real M → Prop) (x : Real M) :=
  ∀ b, ∃ j, b ≤ j ∧ F j x

theorem vanishing_limsup_of_prefix_budget (ad : AD M)
    {F : N M → Real M → Prop} (d : ChoiceDef M F) (horizon : N M → N M)
    (bounds : ∀ j, stretch (size (F j) (horizon j)) (S j) ≤ pow (horizon j)) :
    Dyadic.Vanishes (Often F) := by
  intro k
  let T : N M → Real M → Prop := fun i x => F (plus k i) x
  have dd : ChoiceDef M T := fun i x => d ((Num.const k).add i) x
  have thin i : Thin (T i) (plus k (S i)) := by
    rw [ps]
    exact thin_of_prefix_count (fun x => d (Num.const (plus k i)) x)
      (horizon (plus k i)) _ (bounds (plus k i))
  apply (thin_sum ad dd thin).sub
  intro x hx
  obtain ⟨j,hj,v⟩ := hx k
  obtain ⟨i,rfl⟩ := apart hj
  exact ⟨i,v⟩

/-- These are the actual mistakes for a supplied observation graph and moving
    block query. They are not abstract Bernoulli failures. -/
def BlockError (G : M.obj) (o : Real M) (m n L width : N M) (z : Real M) :=
  Observed G o m z ∧ ¬ BlockAt z n width (pointedWord G o z m n L width)

theorem blockErrorD {Γ : Type u} {C : Ctx M Γ} {G : Γ → M.obj}
    {o x : Γ → Real M} {m n L w : Γ → N M}
    (g : V C G) (a : RV C o) (z : RV C x) (l : Num C m) (k : Num C n)
    (h : Num C L) (wi : Num C w) :
    D C (fun p => BlockError (G p) (o p) (m p) (n p) (L p) (w p) (x p)) :=
  (observedD g a l z).and (blockAtD z k wi (pointedWordD g a z l k h wi)).neg

theorem eventual_pointed_block_of_prefix_budget (ad : AD M) (G : M.obj) (o : Real M)
    {m n L width : Fn M} (hm : Inside m) (hn : Inside n) (hL : Inside L)
    (hw : Inside width) (horizon : N M → N M)
    (bounds : ∀ j, stretch (size (BlockError G o (m j) (n j) (L j) (width j)) (horizon j))
        (S j) ≤ pow (horizon j)) :
    Dyadic.Vanishes (fun z => ¬ ∃ b, ∀ j, b ≤ j → Observed G o (m j) z →
      BlockAt z (n j) (width j) (pointedWord G o z (m j) (n j) (L j) (width j))) := by
  let F := fun j => BlockError G o (m j) (n j) (L j) (width j)
  have d : ChoiceDef M F := fun j z => blockErrorD (V.const G) (RV.const o) z
    ((FnV.fixed hm).call j) ((FnV.fixed hn).call j) ((FnV.fixed hL).call j) ((FnV.fixed hw).call j)
  have lim := vanishing_limsup_of_prefix_budget ad d horizon bounds
  intro k
  apply (lim k).sub
  intro z hz b
  apply byContradiction
  intro h
  apply hz
  refine ⟨b,fun j hj obs => ?_⟩
  exact byContradiction fun bad => h ⟨j,hj,obs,bad⟩

end IU222FO.DigitPredictor

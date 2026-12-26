import KoebeWork.FaceCount
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! An integral potential test for connected links. A label that is constant
around each separate link component defines a closed edge cochain. Its
potential leaves a constant on all faces, by dual connectivity. -/
namespace PlanarHost.PackingData
noncomputable section
open Finset SimpleGraph Equiv
open scoped Classical
universe u v
variable {V : Type u} {G : SimpleGraph V} {a b c : V}
variable (P : PackingData G a b c)

/-- The successor of xy around x is xz when xyz is an oriented face. -/
def turn : Perm G.Dart :=
  (P.rot.trans P.rot).trans (Equiv.mk Dart.symm Dart.symm Dart.symm_symm Dart.symm_symm)

theorem turn_eq (d : G.Dart) : P.turn d = (P.rot (P.rot d)).symm := rfl

@[simp] theorem turn_fst (d : G.Dart) : (P.turn d).fst = d.fst := P.rot_two_snd d

@[simp] theorem turn_snd (d : G.Dart) : (P.turn d).snd = (P.rot d).snd := rfl

@[simp] theorem turn_rot (d : G.Dart) : P.turn (P.rot d) = d.symm := by
  rw [turn_eq,rot_three]

def Integrates (A : Type v) [AddCommGroup A] : Prop :=
  ∀ f : G.Dart → A, (∀ d, f d.symm = - f d) →
    (∀ d, f d + f (P.rot d) + f (P.rot (P.rot d)) = 0) →
    ∃ g : V → A, ∀ d : G.Dart, f d = g d.snd - g d.fst

theorem constant_on_darts {A : Type v} (f : G.Dart → A)
    (hs : ∀ d, f d = f d.symm) (hr : ∀ d, f d = f (P.rot d))
    (d e : G.Dart) : f d = f e := by
  let Q := fun x y => ∀ h : G.Adj x y, f ⟨(x,y),h⟩ = f e
  have eq (x y : V) (h : G.Adj x y) : Q x y ↔ f ⟨(x,y),h⟩ = f e :=
    ⟨fun t => t h, fun t _ => t⟩
  have sym (x y : V) : Q x y ↔ Q y x := by
    constructor <;> intro ht h <;> exact (hs _).trans (ht h.symm)
  have face (x y z : V) (h : P.t x y z) : Q x y ↔ Q y z := by
    let i : G.Dart := ⟨(x,y),P.edge _ _ _ h⟩
    let j : G.Dart := ⟨(y,z),P.edge _ _ _ (P.cyclic _ _ _ h)⟩
    have he : P.rot i = j := Dart.ext _ _ (Prod.ext rfl (P.third_eq i h))
    rw [eq _ _ i.adj,eq _ _ j.adj]
    exact iff_of_eq (congrArg (· = f e) ((hr i).trans (congrArg f he)))
  exact ((P.dual Q sym face _ _ _ _ d.adj e.adj).mpr (fun _ => rfl)) d.adj

theorem link_constant (ex : P.Integrates ℤ) (w : G.Dart → ℤ)
    (hw : ∀ d, w (P.turn d) = w d) (d e : G.Dart) (h : d.fst = e.fst) : w d = w e := by
  have hs (i : G.Dart) : w i.symm = w (P.rot i) := by
    rw [← P.turn_rot,hw]
  let f : G.Dart → ℤ := fun i => w i.symm - w i
  have skew (i) : f i.symm = -f i := by simp [f]
  have closed (i) : f i + f (P.rot i) + f (P.rot (P.rot i)) = 0 := by
    simp only [f, hs, rot_three]
    abel
  obtain ⟨g,hg⟩ := ex f skew closed
  let u := fun i : G.Dart => w i - g i.fst
  have sym (i) : u i = u i.symm := by
    have hi := hg i
    unfold f at hi
    change w i - g i.fst = w i.symm - g i.snd
    omega
  have along (i) : u i = u (P.rot i) := by
    rw [sym i]
    change w i.symm - g i.snd = w (P.rot i) - g i.snd
    rw [hs]
  have := P.constant_on_darts u sym along d e
  unfold u at this
  rwa [h, sub_left_inj] at this

theorem link_one (ex : P.Integrates ℤ) (d e : G.Dart) (h : d.fst = e.fst) :
    P.turn.SameCycle d e := by
  let w := fun i => if P.turn.SameCycle d i then (1 : ℤ) else 0
  have hw (i) : w (P.turn i) = w i := by simp only [w, Perm.sameCycle_apply_right]
  have he := P.link_constant ex w hw d e h
  by_contra hn
  simp [w,hn] at he
  exact he Perm.SameCycle.rfl

variable [Fintype V]

def star (x : V) : Finset G.Dart := univ.filter (fun d => d.fst = x)

@[simp] theorem mem_star {x : V} {d : G.Dart} : d ∈ star (G:=G) x ↔ d.fst = x := by
  simp [star]

theorem roster (ex : P.Integrates ℤ) (x : V) :
    ∃ n : ℕ, ∃ e : Fin n ≃ ↥(star (G:=G) x),
      ∀ i, (e (faceSucc i)).val = P.turn (e i).val := by
  let s := star (G:=G) x
  have hs : P.turn.IsCycleOn (s : Set G.Dart) := by
    refine ⟨⟨?_,P.turn.injective.injOn,?_⟩,?_⟩
    · intro d hd
      exact mem_star.mpr ((P.turn_fst d).trans (mem_star.mp hd))
    · intro d hd
      obtain ⟨e,rfl⟩ := P.turn.surjective d
      exact ⟨e,mem_star.mpr ((P.turn_fst e).symm.trans (mem_star.mp hd)),rfl⟩
    · intro d hd e he
      exact P.link_one ex d e ((mem_star.mp hd).trans (mem_star.mp he).symm)
  have : Nontrivial V := (P.edge _ _ _ P.outer).nontrivial
  obtain ⟨y,hy⟩ := P.connected.preconnected.exists_adj_of_nontrivial x
  let d : G.Dart := ⟨(x,y),hy⟩
  have hd : d ∈ s := mem_star.mpr rfl
  have inside (j : ℕ) : (P.turn ^ j) d ∈ s := by
    induction j with
    | zero => simpa using hd
    | succ j ih =>
      rw [pow_succ',Perm.mul_apply]
      exact hs.1.mapsTo ih
  let f : Fin s.card → s := fun i => ⟨(P.turn ^ i.val) d, inside _⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j h
      exact Fin.ext (hs.injOn_pow_apply hd i.isLt j.isLt (congrArg Subtype.val h))
    · intro e
      obtain ⟨i,hi,hei⟩ := hs.exists_pow_eq hd e.property
      exact ⟨⟨i,hi⟩, Subtype.ext hei⟩
  refine ⟨s.card, Equiv.ofBijective f bij, fun i => ?_⟩
  change (P.turn ^ (faceSucc i).val) d = P.turn ((P.turn ^ i.val) d)
  rw [← Perm.mul_apply,← pow_succ']
  unfold faceSucc
  split
  · rfl
  · rw [show i.val+1 = s.card by omega, hs.pow_card_apply hd]
    rfl

/-- Every link has a spanning contact cycle. Extra edges between the
same neighbors do not enter this construction. -/
theorem link_contact (ex : P.Integrates ℤ) (x : V) :
    ContactCycle (G.induce (G.neighborSet x)) := by
  obtain ⟨n,e,he⟩ := P.roster ex x
  let f : ↥(star (G:=G) x) → G.neighborSet x :=
    fun d => ⟨d.val.snd, (congrArg (fun t => G.Adj t d.val.snd) (mem_star.mp d.property)).mp d.val.adj⟩
  have bij : Function.Bijective f := by
    constructor
    · intro d g h
      apply Subtype.ext
      exact Dart.ext _ _ (Prod.ext ((mem_star.mp d.property).trans (mem_star.mp g.property).symm)
        (congrArg Subtype.val h))
    · intro y
      exact ⟨⟨G.dartOfNeighborSet x y,mem_star.mpr rfl⟩,rfl⟩
  refine ⟨n,e.trans (Equiv.ofBijective f bij),fun i => ?_⟩
  change G.Adj (e i).val.snd (e (faceSucc i)).val.snd
  rw [he,P.turn_snd]
  exact (P.rot (e i).val).adj

private theorem integrate_cycle {A : Type v} [AddCommGroup A] {n : ℕ} (f : Fin n → A)
    (h : ∑ i, f i = 0) : ∃ g : Fin n → A, ∀ i, g (faceSucc i) = g i + f i := by
  let u : ℕ → A := fun k => if hk : k < n then f ⟨k,hk⟩ else 0
  have he (i : Fin n) : u i.val = f i := by simp [u,i.isLt]
  have hz : ∑ k ∈ range n, u k = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [he] using h
  refine ⟨fun i => ∑ k ∈ range i.val, u k, fun i => ?_⟩
  rw [← he i,← sum_range_succ]
  unfold faceSucc
  split
  · rfl
  · rw [show i.val + 1 = n by omega, hz]
    simp

/-- Integration of turns around the single cyclic link at each vertex. -/
theorem local_phase (ex : P.Integrates ℤ) {A : Type v} [AddCommGroup A]
    (b : G.Dart → A) (hb : ∀ x : V, ∑ d ∈ star (G:=G) x, b d = 0) :
    ∃ l : G.Dart → A, ∀ d, l (P.turn d) = l d + b d := by
  have byStar (x : V) : ∃ l : G.Dart → A, ∀ d : G.Dart, d.fst = x → l (P.turn d) = l d + b d := by
    obtain ⟨n,e,he⟩ := P.roster ex x
    have hsum : ∑ i, b (e i).val = 0 := by
      rw [Equiv.sum_comp e (fun d => b d.val)]
      exact (Finset.sum_attach (star x) b).trans (hb x)
    obtain ⟨g,hg⟩ := integrate_cycle (fun i => b (e i).val) hsum
    let l : G.Dart → A :=
      fun d => if h : d.fst = x then g (e.symm ⟨d,mem_star.mpr h⟩) else 0
    have hli (i : Fin n) : l (e i).val = g i := by
      unfold l
      rw [dite_eq_left (mem_star.mp (e i).property)]
      exact congrArg g (e.symm_apply_apply i)
    refine ⟨l, fun d hd => ?_⟩
    obtain ⟨i,hi⟩ := e.surjective ⟨d,mem_star.mpr hd⟩
    have hei : (e i).val = d := congrArg Subtype.val hi
    rw [← hei,← he,hli,hli,hg]
  choose l hl using byStar
  refine ⟨fun d => l d.fst d, fun d => ?_⟩
  dsimp only
  rw [P.turn_fst]
  exact hl _ d rfl

end
end PlanarHost.PackingData

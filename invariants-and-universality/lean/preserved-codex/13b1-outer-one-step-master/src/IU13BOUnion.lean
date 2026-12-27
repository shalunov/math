import IU13BOExtension

/-! Decode a chain, which may start far above the root and skip levels.
The i-th slot of its (i+2)-nd node is defined. These entries produce a
single coherent path by Separation on the ground sequence. -/
noncomputable section
namespace IU13B.Outer
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor IU13B.Search ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M} {g : Ground}
variable {a : Assignment} {e : Search.Enum} {v : ℕ → Second} {T Y : Z} {k : ℕ} {s : Stem}
variable {R : Z}

theorem nonempty_word (tr : Tree a e v T) {x : Z} (hx : x ∈ T) (nx : x ≠ ∅) :
    ∃ (s : Stem) (k n : ℕ) (w : Fin n → Z), x = word (tag s k) n w ∧
      ∀ j, w j ∈ alphabet := by
  obtain ⟨s,k,n,f,rfl,_⟩ := ((tr _).mp hx).resolve_left nx
  exact ⟨s,k,n,_,rfl,fun j => in_alphabet (f j)⟩

theorem sequence_words (tr : Tree a e v T) (edge : Edges T R)
    {c : ℕ → Z} (l : Chain T R c) :
    ∃ (s : Stem) (k : ℕ) (n : ℕ → ℕ) (w : ∀ i, Fin (n i) → Z),
      (∀ i, c (i+2) = node s k (n i) (w i)) ∧ (∀ i j, w i j ∈ alphabet) ∧
      (∀ i, i < n i) ∧ ∀ i j, i ≤ j → tab (n i) (w i) ⊆ tab (n j) (w j) := by
  have nx (i) : c (i+1) ≠ ∅ := by
    obtain ⟨_,_,_,e,_⟩ := ((edge _ _).mp (l.2 i)).2.2
    rw [e]
    exact pair_ne _ _
  choose t k d w eq m using fun i => nonempty_word tr (l.1 _) (nx i)
  have step (i) : tag (t i) (k i) = tag (t (i+1)) (k (i+1)) ∧ d i < d (i+1) ∧
      tab (d i) (w i) ⊆ tab (d (i+1)) (w (i+1)) := by
    have h := ((edge _ _).mp (l.2 (i+1))).2.2
    rw [eq (i+1),eq i] at h
    exact longer_iff.mp h
  have head (i) : tag (t i) (k i) = tag (t 0) (k 0) := by
    induction i with
    | zero => rfl
    | succ i ih => exact (step i).1.symm.trans ih
  have depth (i) : i ≤ d i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (step i).2.1)
  refine ⟨t 0,k 0,fun i => d (i+1),fun i => w (i+1),?_,fun _ => m _,fun i => depth (i+1),?_⟩
  · intro i
    rw [eq (i+1),head]
    rfl
  · intro i j h
    induction j,h using Nat.le_induction with
    | base => exact fun _ e => e
    | succ j _ ih => exact fun _ e => (step (j+1)).2.2 (ih e)

namespace Syntax
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "allm" => IUActualGroundForcing.Membership.A
def pick : Formula :=
  (fun (N A C p : Tm) => Eb N fun i => Eb A fun z => exm fun b => exm fun n => exm fun w =>
    both (equal p (op i z))
      (both (member (op i (op b (op n w))) C) (member (op i z) w)))
    (bound 0) (bound 1) (bound 2) (bound 3) 4

theorem pick_ok : pick.Scoped 4 := by decide
end Syntax

theorem union_mem (sep : Separates g.M) {c : ℕ → Z} (mc : seqCode c ∈ g.M)
    {n : ℕ → ℕ} {w : ∀ i, Fin (n i) → Z}
    (eq : ∀ i, c i = node s k (n i) (w i)) (m : ∀ i j, w i j ∈ alphabet)
    (d : ∀ i, i < n i) : seqCode (fun i => w i ⟨i,d i⟩) ∈ g.M := by
  have ma := (banks g sep).2.1
  have mo := g.U.omega_mem
  have cv : Params g.M [seqCode c,alphabet,omegaSet] :=
    cons (cons (cons (by simp [Params]) mo) ma) mc
  have box := (g.B.checkFragment g.P).prod mo ma
  have q : DecisionFormula.Separate g.M (prod omegaSet alphabet)
      (fun p => ∃ i ∈ omegaSet, ∃ z ∈ alphabet, ∃ b ∈ g.M, ∃ l ∈ g.M, ∃ u ∈ g.M,
        p = pair i z ∧ pair i (pair b (pair l u)) ∈ seqCode c ∧ pair i z ∈ u) :=
    cut g.P g.B sep _ cv _ Syntax.pick_ok box
  obtain ⟨D,md,r⟩ := q
  suffices seqCode (fun i => w i ⟨i,d i⟩) = D by rwa [this]
  apply ZFSet.ext
  intro p
  constructor
  · intro l
    obtain ⟨i,rfl⟩ := mem_range.mp l
    have h := pair_mem_prod.mpr ⟨mem_omegaSet i,m i ⟨i,d i⟩⟩
    have y := (seqCode_iff c i _).mpr (eq i).symm
    obtain ⟨b,t⟩ := parts g.P (parts g.P (g.P.down mc y)).2
    obtain ⟨u,v⟩ := parts g.P t
    exact (r _ (g.P.down box h)).mpr ⟨h,_,mem_omegaSet i,_,m i ⟨i,d i⟩,
      _,b,_,u,_,v,rfl,y,(tab_at (w i) ⟨i,d i⟩ _).mpr rfl⟩
  · intro l
    obtain ⟨i,hi,_,_,_,_,_,_,_,_,rfl,y,h⟩ := ((r _ (g.P.down md l)).mp l).2
    obtain ⟨i,rfl⟩ := mem_range.mp hi
    obtain ⟨_,e⟩ := pair_inj.mp (((seqCode_iff _ _ _).mp y).trans (eq i))
    obtain ⟨_,rfl⟩ := pair_inj.mp e
    exact (seqCode_iff _ _ _).mpr ((tab_at (w i) ⟨i,d i⟩ _).mp h)

end IU13B.Outer

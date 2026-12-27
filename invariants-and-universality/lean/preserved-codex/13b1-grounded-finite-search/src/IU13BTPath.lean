import IU13BTWords

/-! A path is a single sequence, starting with its header. Insertion and
deletion of the header preserve actual ground membership. -/
noncomputable section
namespace IU13B.Search
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M}
variable {a : Assignment} {e : Enum} {v : ℕ → Second} {T : Z} {k : ℕ} {s : Stem}
variable {g : Ground}

def Path (T : Z) (u : ℕ → Z) :=
  ∀ n, spell (List.ofFn (fun j : Fin n => u j.val)) ∈ T

def prepend (h : Z) (w : ℕ → Z) : ℕ → Z
  | 0 => h
  | n+1 => w n

theorem path_iff (tr : Tree a e v T) (u : ℕ → Z) :
    Path T u ↔ ∃ s k, u 0 = tag s k ∧ Branch T s k (fun i => u (i+1)) := by
  constructor
  · intro h
    have first : spell [u 0] ∈ T := by simpa [List.ofFn_succ] using h 1
    obtain ⟨l,eq,t⟩ := (words tr _).mp first
    obtain rfl := spell_inj eq
    rcases t with t | ⟨s,k,n,f,t,_⟩
    · contradiction
    have he := (List.cons.inj t).1
    refine ⟨s,k,he,fun m => ?_⟩
    have r := h (m+1)
    rw [List.ofFn_succ,spell_word] at r
    change pair (u 0) _ ∈ T at r
    rw [he] at r
    exact r
  · rintro ⟨s,k,he,w⟩ (_|n)
    · rw [List.ofFn_zero]
      exact (tr _).mpr (.inl rfl)
    · rw [List.ofFn_succ,spell_word]
      change pair (u 0) _ ∈ T
      rw [he]
      exact w n

namespace Expr
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "allm" => IUActualGroundForcing.Membership.A
def shift : Formula :=
  (fun (N X S W z : Tm) => Eb N fun i => Eb X fun p => Eb N fun j =>
    both (equal z (op j p)) (both (member (op i j) S) (member (op i p) W)))
    (bound 0) (bound 1) (bound 2) (bound 3) (bound 4) 5

theorem shift_ok : shift.Scoped 5 := by decide
end Expr

theorem at_bound (w : ℕ → Z) (i : ℕ) : w i ∈ sUnion (sUnion (seqCode w)) :=
  snd_bound ((seqCode_iff w i _).mpr rfl)

theorem prepend_mem (sep : Separates g.M) (rep : Replaces g.M)
    {h : Z} (mh : h ∈ g.M) {w : ℕ → Z} (mw : seqCode w ∈ g.M) :
    seqCode (prepend h w) ∈ g.M := by
  let X := sUnion (sUnion (seqCode w))
  have b := g.B.checkFragment g.P
  have n := g.U.omega_mem
  have mx := b.sUnion (b.sUnion mw)
  have ms := machine_mem g sep rep Primrec.succ
  have cv : Params g.M [seqCode w,machine Nat.succ,X,omegaSet] :=
    cons (cons (cons (cons (by simp [Params]) n) mx) ms) mw
  have box := b.prod n mx
  have q : DecisionFormula.Separate g.M (prod omegaSet X)
      (fun z => ∃ i ∈ omegaSet, ∃ p ∈ X, ∃ j ∈ omegaSet,
        z = pair j p ∧ pair i j ∈ machine Nat.succ ∧ pair i p ∈ seqCode w) :=
    cut g.P g.B sep _ cv _ Expr.shift_ok box
  obtain ⟨D,md,r⟩ := q
  have eq : seqCode (prepend h w) = {pair (digit 0) h} ∪ D := by
    apply ZFSet.ext
    intro z
    rw [mem_union,mem_singleton]
    constructor
    · intro p
      obtain ⟨i,rfl⟩ := mem_range.mp p
      cases i with
      | zero => exact .inl rfl
      | succ i =>
        have k := pair_mem_prod.mpr ⟨mem_omegaSet (i+1),at_bound w i⟩
        exact .inr ((r _ (g.P.down box k)).mpr ⟨k,_,mem_omegaSet i,_,at_bound w i,_,
          mem_omegaSet (i+1),rfl,(machine_iff _ _ _).mpr rfl,(seqCode_iff _ _ _).mpr rfl⟩)
    · rintro (rfl | l)
      · exact (seqCode_iff _ _ _).mpr rfl
      obtain ⟨i,hi,p,_,j,hj,rfl,u,t⟩ := ((r _ (g.P.down md l)).mp l).2
      obtain ⟨i,rfl⟩ := mem_range.mp hi
      obtain ⟨j,rfl⟩ := mem_range.mp hj
      obtain rfl := (machine_iff _ _ _).mp u
      exact (seqCode_iff _ _ _).mpr ((seqCode_iff w i p).mp t)
  rw [eq]
  exact b.union (b.singleton (b.pair (g.nat 0) mh)) md

def OldPath (M T : Z) := ∃ u, seqCode u ∈ M ∧ Path T u

theorem old_path_iff (sep : Separates g.M) (rep : Replaces g.M) (tr : Tree a e v T) :
    OldPath g.M T ↔ OldBranch g.M T := by
  constructor
  · rintro ⟨u,mu,p⟩
    obtain ⟨s,k,_,h⟩ := (path_iff tr u).mp p
    have b := g.B.checkFragment g.P
    exact ⟨s,k,_,tail_mem sep rep (b.sUnion (b.sUnion mu)) mu (at_bound u),h⟩
  · rintro ⟨s,k,w,mw,h⟩
    have m : tag s k ∈ g.M := (g.B.checkFragment g.P).pair (g.nat _) (g.nat _)
    exact ⟨_,prepend_mem sep rep m mw,(path_iff tr _).mpr ⟨s,k,rfl,h⟩⟩

end IU13B.Search

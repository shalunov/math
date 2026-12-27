import IU13BTBranch

/-! Separation on the actual ground sequence recovers both tapes. -/
noncomputable section
namespace IU13B.Search
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M}
variable {a : Assignment} {e : Enum} {v : ℕ → Second} {T : Z} {k : ℕ} {s : Stem}

namespace Expr
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "allm" => IUActualGroundForcing.Membership.A
def readBit (b : Bool) : Formula :=
  (fun (W j i : Tm) => exm fun d => exm fun R =>
    both (member (op i (op d R)) W) (exm fun x => exm fun y =>
      both (member (op j (op x y)) R) (member i (if b then y else x))))
    (bound 0) (bound 1) (bound 2) 3

theorem readBit_ok (b : Bool) : (readBit b).Scoped 3 := by cases b <;> decide
end Expr

def ReadBit (M W j i : Z) (b : Bool) :=
  ∃ d ∈ M, ∃ R ∈ M, pair i (pair d R) ∈ W ∧
    ∃ x ∈ M, ∃ y ∈ M, pair j (pair x y) ∈ R ∧ i ∈ (if b then y else x)

theorem read_tapes (g : Ground) (sep : Separates g.M) {w : ℕ → Z}
    (mw : seqCode w ∈ g.M) {f : ℕ → Frame k} (h : ∀ i, w i = (f i).key)
    (j : Fin k) (b : Bool) : tape (if b then dy f j else dx f j) ∈ g.M := by
  have cv : Params g.M [digit j.val,seqCode w] :=
    cons (cons (by simp [Params]) mw) (g.nat _)
  have t : DecisionFormula.Separate g.M omegaSet
      (fun i => ReadBit g.M (seqCode w) (digit j.val) i b) := by
    cases b
    · exact cut g.P g.B sep _ cv _ (Expr.readBit_ok false) g.U.omega_mem
    · exact cut g.P g.B sep _ cv _ (Expr.readBit_ok true) g.U.omega_mem
  obtain ⟨D,md,r⟩ := t
  suffices D = tape (if b then dy f j else dx f j) by rwa [← this]
  apply ZFSet.ext
  intro z
  constructor
  · intro l
    obtain ⟨hz,d,_,R,_,p,x,_,y,_,q,u⟩ := (r z (g.P.down md l)).mp l
    obtain ⟨i,rfl⟩ := mem_range.mp hz
    obtain ⟨rfl,rfl⟩ := pair_inj.mp (((seqCode_iff _ i _).mp p).trans (h i))
    obtain ⟨rfl,rfl⟩ := (row_at _ _ j _ _).mp q
    cases b <;> simpa only [Bool.false_eq_true,ite_false,ite_true,mem_tape,dx,dy] using u
  · intro l
    have hz := tape_subset _ l
    obtain ⟨i,rfl⟩ := mem_range.mp hz
    have p := (seqCode_iff w i _).mpr (h i).symm
    obtain ⟨mn,mr⟩ := parts g.P (parts g.P (g.P.down mw p)).2
    obtain ⟨mx,my⟩ := row_parts g.P mr j
    refine (r _ (g.nat i)).mpr ⟨mem_omegaSet i,_,mn,_,mr,p,_,mx,_,my,
      (row_at _ _ j _ _).mpr ⟨rfl,rfl⟩,?_⟩
    cases b <;> simpa only [Bool.false_eq_true,ite_false,ite_true,mem_tape,dx,dy] using l

def OldBad (M : Z) (a : Assignment) (v : ℕ → Second) :=
  ∃ b, Allowed M b ∧ ∃ L : C → C, Respects L a ∧
    (∀ x ∈ b.H, tape (L x) ∈ M) ∧ ∀ i, ¬ Second.Compatible L b (v i)

theorem bad_iff {Y : Z} (eq : range (sndCode ∘ v) = Y) :
    OldBad M a v ↔ ¬ Safe M a Y := by
  constructor
  · rintro ⟨b,m,L,h,t,w⟩ safe
    obtain ⟨c,hc,r⟩ := safe b m L h t
    rw [← eq] at hc
    obtain ⟨i,u⟩ := mem_range.mp hc
    rw [← snd_inj u] at r
    exact w i r
  · intro hn
    by_contra l
    apply hn
    intro b m L h t
    by_contra fail
    exact l ⟨b,m,L,h,t,fun i r => fail ⟨v i,eq ▸ mem_range.mpr ⟨i,rfl⟩,r⟩⟩

theorem bad_of_branch {g : Ground} (sep : Separates g.M) (tr : Tree a e v T)
    (en : Lists e a) (cv : ∀ i, Dom a (v i)) {w : ℕ → Z} (mw : seqCode w ∈ g.M)
    (h : Branch T s k w) : OldBad g.M a v := by
  obtain ⟨f,eq,p,c⟩ := (branch_iff tr _ _ _).mp h
  have r := diagonal (fun i => (p i).1) c
  have inj := injective_of_reads (r 0) (p 0).2.1
  obtain ⟨L,l,u⟩ := complete_labels inj (fixed_labels en p r)
  refine ⟨candidate s (dx f),?_,L,l,?_,?_⟩
  · intro x hx
    obtain ⟨j,rfl⟩ := (candidate_iff _ _ _).mp hx
    exact read_tapes g sep mw eq j false
  · intro x hx
    obtain ⟨j,rfl⟩ := (candidate_iff _ _ _).mp hx
    rw [u]
    exact read_tapes g sep mw eq j true
  · intro i
    exact (reject_iff l (cv i) s u).mp
      ((finite_reject (r i) _ _ _ (p i).2.2.2.1).mp (p i).2.2.2.2)

end IU13B.Search

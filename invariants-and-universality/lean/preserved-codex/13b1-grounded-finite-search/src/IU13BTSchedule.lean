import IU13BTSelect

/-! Restrict the ground level relation to windows of the original finite
tuple of full tapes. Only this auxiliary choice uses a witness parameter. -/
noncomputable section
namespace IU13B.Search
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M}
variable {a : Assignment} {e : Enum} {v : ℕ → Second} {T : Z} {k : ℕ} {s : Stem}
variable {g : Ground} {D : Z}

def Panel (M k z U : Z) :=
  ∃ d ∈ M, ∃ R ∈ M, z = pair d R ∧ Each M k R fun j x y =>
    ∃ u ∈ M, ∃ v ∈ M, pair j (pair u v) ∈ U ∧ Match d x u ∧ Match d y v

theorem panel_iff (P : InternalForcing M) {f : Frame k} {x y : Vec k}
    (mf : f.key ∈ M) (mu : rows x y ∈ M) :
    Panel M (digit k) f.key (rows x y) ↔ Reads f x y := by
  obtain ⟨md,mr⟩ := parts P mf
  constructor
  · rintro ⟨_,_,_,_,eq,l⟩ j
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    obtain ⟨u,_,t,_,b,r,p⟩ := (each_iff P mr).mp l j
    obtain ⟨rfl,rfl⟩ := (row_at x y j _ _).mp b
    exact ⟨(match_digits _ _ _).mp r,(match_digits _ _ _).mp p⟩
  · intro l
    refine ⟨_,md,_,mr,rfl,(each_iff P mr).mpr ?_⟩
    intro j
    obtain ⟨mx,my⟩ := row_parts P mu j
    exact ⟨_,mx,_,my,(row_at _ _ j _ _).mpr ⟨rfl,rfl⟩,(match_digits _ _ _).mpr (l j).1,
      (match_digits _ _ _).mpr (l j).2⟩

namespace Expr
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "allm" => IUActualGroundForcing.Membership.A
def panel (k z U : Tm) := exm fun d => exm fun R =>
  both (equal z (op d R)) (each k R fun j x y => exm fun u => exm fun v =>
    both (member (op j (op u v)) U)
      (both (Tables.Syntax.fits d x u) (Tables.Syntax.fits d y v)))

def schedule : Formula :=
  (fun (N X D s k U p : Tm) => Eb N fun i => Eb X fun z =>
    both (equal p (op i z)) (both (member (op s (op k (op i z))) D) (panel k z U)))
    (bound 0) (bound 1) (bound 2) (bound 3) (bound 4) (bound 5) (bound 6) 7

theorem schedule_ok : schedule.Scoped 7 := by decide
end Expr

theorem schedule_mem (sep : Separates g.M) (md : D ∈ g.M) (step : Levels a e v D)
    (s : Stem) {x y : Vec k} (mu : rows x y ∈ g.M) :
    ∃ R ∈ g.M, ∀ i z, pair (digit i) z ∈ R ↔
      ∃ f : Frame k, z = f.key ∧ Good a e v s i f ∧ Reads f x y := by
  have ma := (banks g sep).2.1
  have n := g.U.omega_mem
  have cv : Params g.M [rows x y,digit k,idOf s,D,alphabet,omegaSet] :=
    cons (cons (cons (cons (cons (cons (by simp [Params]) n) ma) md) (g.nat _)) (g.nat _)) mu
  have box := (g.B.checkFragment g.P).prod n ma
  have q : DecisionFormula.Separate g.M (prod omegaSet alphabet)
      (fun p => ∃ i ∈ omegaSet, ∃ z ∈ alphabet,
        p = pair i z ∧ pair (idOf s) (pair (digit k) (pair i z)) ∈ D ∧
          Panel g.M (digit k) z (rows x y)) :=
    cut g.P g.B sep _ cv _ Expr.schedule_ok box
  obtain ⟨R,mr,r⟩ := q
  refine ⟨R,mr,fun i z => ?_⟩
  constructor
  · intro h
    obtain ⟨_,_,_,hz,eq,l,u⟩ := ((r _ (g.P.down mr h)).mp h).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    obtain ⟨f,rfl,w⟩ := (step s k i z).mp l
    exact ⟨_,rfl,w,(panel_iff g.P (g.P.down ma hz) mu).mp u⟩
  · rintro ⟨f,rfl,l,w⟩
    have m := in_alphabet f
    have h := pair_mem_prod.mpr ⟨mem_omegaSet i,m⟩
    exact (r _ (g.P.down box h)).mpr ⟨h,_,mem_omegaSet i,_,m,rfl,
      (step _ _ _ _).mpr ⟨_,rfl,l⟩,(panel_iff g.P (g.P.down ma m) mu).mpr w⟩

def OldBranch (M T : Z) := ∃ s k w, seqCode w ∈ M ∧ Branch T s k w

theorem branch_of_bad (l : Inputs g a e v) (sep : Separates g.M) (rep : Replaces g.M)
    (tr : Tree a e v T) (bad : OldBad g.M a v) : OldBranch g.M T := by
  obtain ⟨s,k,x,y,mu,o⟩ := old_offer l bad
  obtain ⟨D,md,step⟩ := levels_mem l sep rep
  obtain ⟨R,mr,r⟩ := schedule_mem sep md step s mu
  have pick (i) : ∃ z ∈ alphabet, pair (digit i) z ∈ R := by
    obtain ⟨f,h,w⟩ := o i
    exact ⟨_,in_alphabet f,(r i _).mpr ⟨_,rfl,h,w⟩⟩
  obtain ⟨w,mw,rw'⟩ := select_mem sep rep (banks g sep).2.1 mr pick
  choose f eq good read using fun i => (r i _).mp (rw' i)
  refine ⟨s,k,w,mw,(branch_iff tr s k w).mpr ⟨f,eq,good,?_⟩⟩
  intro i j a b hi hj
  exact ⟨((read i a).1 b hi).trans ((read j a).1 b hj).symm,
    ((read i a).2 b hi).trans ((read j a).2 b hj).symm⟩

theorem old_exact (l : Inputs g a e v) (sep : Separates g.M) (rep : Replaces g.M)
    (tr : Tree a e v T) {Y : Z} (eq : range (sndCode ∘ v) = Y) :
    OldBranch g.M T ↔ ¬ Safe g.M a Y := by
  rw [← bad_iff eq]
  exact ⟨fun ⟨_,_,_,mw,h⟩ => bad_of_branch sep tr l.lists l.cover mw h,
    branch_of_bad l sep rep tr⟩

end IU13B.Search

import CohenAssembly.Theorem
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenCut
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
open CohenInternal
open RR.Internal.Listing.Lottery.Shift
variable {a₀ b₀ u₀ p₀ : N M} {α β γ δ ε ζ η : Fn M}
open CohenAssembly

def cheap (e : N M) (V Y : Real M) (n k : N M) :=
  ∀ t, stretch (size (trial e V Y k t) t) (S n) ≤ pow t

/-- Decide the price of a finite word in V' before substituting Y's prefix. -/
theorem cheapPC (e : N M) (u : TLe y (jump (jump V))) :
    Check (bit (jump (jump V))) (fun i => cheap e V y (lo i) (hi i)) := by
  let F (p t : N M) := ¬stretch (size (trial e V (sample (hi p)) (lo (hi p)) t) t)
      (S (lo p)) ≤ pow t
  have q := jump_query (X:=V) (P:=F)
    (Check.le (shiftPC (trialCount e (Digits.fixed (TLe.refl V)) (Digits.word ident.left.right)
      ident.left.right.left ident.right) ident.left.left.succ) (shiftPC (kon 1) ident.right)).neg
  have d : Check (bit (jump (jump V))) (fun i => ¬∃ t, F i t) :=
    Computes.trans (le_jump _) q.neg
  apply (d.pre (ident.left.pair ((Digits.fixed u).tab ident.right))).congr
  intro i
  simp only [F,lo_cp,hi_cp,show lo (Cyl y (hi i)) = hi i from lo_tab _ _,
    ← trial_ext e V _ (sample_agrees y (hi i)),not_exists,not_not]
  exact Iff.rfl

/-- The V'' cone below a random extension by a tape random over V''
intersects that extension only in the lower cone of V. -/
theorem intersection (h : TLe y (join V s)) (u : TLe y (jump (jump V)))
    (rnd : MartinLof (jump (jump V)) s) : TLe y V := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨e,p⟩ := program_of_le h
  have all (n) : ∃ k, cheap e V y n k := by
    obtain ⟨m,b⟩ := mass_vanishes e hn (S n)
    exact ⟨m,fun t => le_of_lt (b m (refl _) t)⟩
  obtain ⟨f,d,q⟩ := choose_check (P:=cheap e V y) (cheapPC e u) all
  have g : Stages (jump (jump V)) (fun n => trial e V y (f n)) := by
    constructor
    · exact fun _ => trialL _ _ _ _
    · exact fun _ _ _ l _ t => writes.grow t l
    exact writesPC e ((Digits.fixed ((le_jump V).trans (le_jump _))).weave
      (Digits.word ident.right.right)) ident.right.left (d.ap ident.left) (Digits.fixed u)
  obtain ⟨n,v⟩ := g.pass q rnd
  obtain ⟨t,r⟩ := Runs.prefix p (f n)
  exact v t r

end CohenCut

import CohenInternal.Shares
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenInternal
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

variable {X Y Z : N M → Real M} {α β γ δ ε : Fn M}

theorem trialCount (e : N M) (x : Digits A X) (y : Digits A Y)
    (a : Computes (bit A) α) (b : Computes (bit A) β) :
    Computes (bit A) (fun i => size (trial e (X i) (Y i) (α i) (β i)) (β i)) :=
  sizePC (P:=fun i => trial e (X i) (Y i) (α i) (β i)) b (fun _ => trialL _ _ _ _ _)
    (writesPC e ((x.pre ident.left).weave (Digits.word ident.right)) (b.ap ident.left)
      (a.ap ident.left) (y.pre ident.left))

theorem bothCount (e d : N M) (x : Digits A X) (y : Digits A Y) (z : Digits A Z)
    (a : Computes (bit A) α) (b : Computes (bit A) β) (c : Computes (bit A) γ) :
    Computes (bit A) (fun i => size (both e d (X i) (Y i) (Z i) (α i) (β i) (γ i)) (γ i)) := by
  apply sizePC (P:=fun i => both e d (X i) (Y i) (Z i) (α i) (β i) (γ i))
    c (fun _ => bothL _ _ _ _ _ _ _ _)
  have g := (x.pre ident.left).weave (Digits.word ident.right)
  exact (writesPC e g (c.ap ident.left) (a.ap ident.left) (y.pre ident.left)).both
    (writesPC d g (c.ap ident.left) (b.ap ident.left) (z.pre ident.left))

theorem boundPC (e d : N M) (x : Digits A X) (y : Digits A Y) (z : Digits A Z)
    (l : Computes (bit A) α) (k : Computes (bit A) β) (j : Computes (bit A) γ)
    (t : Computes (bit A) δ) (h : Computes (bit A) ε) :
    Check (bit A) (fun i => testBound e d (X i) (Y i) (Z i) (α i) (β i) (γ i) (δ i) (ε i)) :=
  Check.le (shiftPC (trialCount e x y k t) h) (shiftPC (shiftPC (bothCount e d x y z k j h) t) l)

theorem two_queries {F : N M → N M → N M → Prop}
    (u : Check (bit A) (fun i => F (lo (lo i)) (hi (lo i)) (hi i))) :
    Check (bit (jump (jump A))) (fun i => ∀ p, ∃ h, F i p h) := by
  have g := jump_query (X:=A) (P:=fun i h => F (lo i) (hi i) h) u
  have m := jump_query (X:=jump A) (P:=fun i p => ¬∃ h, F i p h) g.neg
  exact m.neg.congr fun _ => by simp

def tailShare (e d : N M) (V B G : Real M) (l j m : N M) :=
  ∀ k, m ≤ k → share e d V B G l k j

theorem tailPC (e d : N M) (x : Digits A X) (y : Digits A Y) (z : Digits A Z)
    (l : Computes (bit A) α) (j : Computes (bit A) β) (m : Computes (bit A) γ) :
    Check (bit (jump (jump A))) (fun i => tailShare e d (X i) (Y i) (Z i) (α i) (β i) (γ i)) := by
  let F (i p h : N M) := testBound e d (X i) (Y i) (Z i) (α i)
    (plus (γ i) (lo p)) (β i) (hi p) h
  have r := two_queries (A:=A) (F:=F)
    (boundPC e d (x.pre ident.left.left) (y.pre ident.left.left) (z.pre ident.left.left)
      (l.ap ident.left.left) ((m.ap ident.left.left).add ident.left.right.left)
      (j.ap ident.left.left) ident.left.right.right ident.right)
  apply r.congr
  intro i
  constructor
  · intro u k km t
    obtain ⟨b,rfl⟩ := apart km
    simpa only [F,lo_cp,hi_cp] using u (cp b t)
  exact fun v p => v _ (leP _ _) _

def positive (e d : N M) (V B G : Real M) (l : N M) :=
  ∀ j, ∃ m, tailShare e d V B G l j m

theorem positiveD (e d : N M) (V B G : Real M) : LocalPred M (positive e d V B G) := by
  have q := tailPC e d (Digits.fixed ((join_l V B).trans (join_l _ G)))
    (Digits.fixed ((join_r V B).trans (join_l _ G))) (Digits.fixed (join_r _ G))
    ident.left ident.right.left ident.right.right
  intro Γ A j a
  apply D.allN
  apply D.exN
  exact (q.localPred (a.up.up.cp ((Num.norm (IU823FO.V.last A)).up.cp
    (Num.norm (IU823FO.V.last _))))).congr fun _ => by simp only [lo_cp,hi_cp]

theorem tailShare.change (u : tailShare e d V B G l j m) (g : Agree G y j) :
    tailShare e d V B y l j m := fun _ h => (u _ h).change g

theorem tailShare.shorter (u : tailShare e d V B G l j m) (g : n ≤ j) :
    tailShare e d V B G l n m := fun _ h => (u _ h).shorter g

end CohenInternal

import L821Greedy

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z} {z : ZFModel M}

variable {X Y W : Type} [GameData M X] [GameData M Y] [GameData M W]
open InvariantsUniversality.Chapter8.ClassHitTests
open scoped ENNReal

variable (s : List ℕ → ℕ) (x y : Tape)

theorem two_moves (u : List ℕ) (n : ℕ) :
    let p := greedyPlay s x y u
    let i := u.length + 2*n
    (p i).unpair.2 = (y n).toNat ∧ p (i+1) = s (before p (i+1)) := by
  let h := greedyHist s x y u n
  let i := u.length + 2*n
  let a := Nat.pair (pickBlock s x h (y n).toNat) (y n).toNat
  let p := greedyPlay s x y u
  have e : before p i = h := by
    simpa only [greedy_length] using greedy_initial s x y u n
  have r : before p (i+1+1) = h ++ [a] ++ [s (h ++ [a])] := by
    have l : (greedyHist s x y u (n+1)).length = i+1+1 := by
      rw [greedy_length]; unfold i; omega
    rw [← l,greedy_initial]
    rfl
  rw [before_add,before_add,e,List.append_assoc,List.append_assoc] at r
  have t : [p i,p (i+1)] = [a,s (h ++ [a])] := List.append_cancel_left r
  have b : p i = a := (List.cons.inj t).1
  have c : p (i+1) = s (h ++ [a]) := (List.cons.inj (List.cons.inj t).2).1
  change (p i).unpair.2 = (y n).toNat ∧ p (i+1) = s (before p (i+1))
  rw [before_add,e,b,c]
  exact ⟨by simp [a],rfl⟩

theorem greedy_follows_I : follows s false (greedyPlay s x y [s []]) := by
  intro n
  simp only [Bool.toNat_false,Nat.add_zero]
  cases n with
  | zero =>
    have e : before (greedyPlay s x y [s []]) 1 = [s []] := greedy_initial s x y [s []] 0
    rw [before_add] at e
    simpa [before] using e
  | succ n =>
    have r := (two_moves s x y [s []] n).2
    rw [show 2*(n+1) = [s []].length+2*n+1 by simp; omega]
    exact r

theorem witness_I : catY (greedyPlay s x y [s []]) = y := by
  funext n
  have r := (two_moves s x y [s []] n).1
  rw [show [s []].length+2*n = 2*n+1 by simp [Nat.add_comm]] at r
  unfold catY
  rw [r]
  cases y n <;> rfl

theorem greedy_follows_II : follows s true (greedyPlay s x y []) := by
  intro n
  simpa only [List.length_nil,Nat.zero_add,Bool.toNat_true] using (two_moves s x y [] n).2

def blank821 : Tape := fun _ => false

theorem blank_in (z : ZFModel M) : realIn M blank821 := by
  apply IPred.tape (z:=z)
  exact ((IFun.id z ℕ).equal (IFun.id z ℕ)).not.congr fun _ => by simp [blank821]

theorem no_category_I {R : Z} (total : Total M R) (a : IFun z s)
    (win : ∀ p, playIn M p → follows s false p → (catPay R p ↔ false = false)) : False := by
  obtain ⟨w,hw,c,d⟩ := internal_generic z (coded_bank a) (bank_dense s) (track [s []])
  obtain ⟨v,hv,r⟩ := total w hw
  have q := (win _ (greedy_in a hw hv [s []]) (greedy_follows_I s w v)).mpr rfl
  unfold catPay at q
  rw [greedy_realizes s w v [s []] (bank_generic (Set.mem_iInter.mpr d)) c,witness_I] at q
  exact q r

def categoryAnswer (s : List ℕ → ℕ) (x : Tape) : Tape := catY (greedyPlay s x blank821 [])

theorem category_II {R : Z} (a : IFun z s)
    (win : ∀ p, playIn M p → follows s true p → (catPay R p ↔ true = false))
    (hx : realIn M x) (d : x ∈ ⋂ n, bank s n) : holds R x (categoryAnswer s x) := by
  have q := win _ (greedy_in a hx (blank_in z) []) (greedy_follows_II s x blank821)
  have c : x ∈ rawCylinder (track []) := by
    change tapePrefix x 0 = []
    simp
  unfold catPay at q
  rw [greedy_realizes s x blank821 [] (bank_generic d) c] at q
  exact of_not_not fun b => Bool.noConfusion (q.mp b)

end IU821Internal


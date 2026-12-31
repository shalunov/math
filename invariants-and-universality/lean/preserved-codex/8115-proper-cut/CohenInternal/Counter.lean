import CohenInternal.Recovery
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
variable {X Y Z : Γ → Real M} {I J K₀ H L Q T : Γ → N M} {p : N M}

theorem bothSizeD (e d : N M) (V G : Real M) (j : N M) (b : RV C X)
    (k : Num C K₀) (t : Num C T) :
    Num C (fun i => size (both e d V (X i) G (K₀ i) j (T i)) (T i)) := by
  apply countD (P:=fun i => slice (both e d V (X i) G (K₀ i) j (T i)) (T i))
  apply D.exR
  let z := RV.view (IU823FO.V.last C.up)
  exact ((Num.norm (IU823FO.V.last C)).up.eq (cylD z t.up.up)).and
    ((LeastPredecessor.Internal.trialD (Num.const _) (RV.const _) b.up.up k.up.up t.up.up z).and
    (LeastPredecessor.Internal.trialD (Num.const _) (RV.const _) (RV.const _) (Num.const _) t.up.up z))

theorem shareD (e d : N M) (V G : Real M) (l j : N M) (b : RV C X)
    (k : Num C K₀) : D C (fun i => share e d V (X i) G l (K₀ i) j) := by
  apply D.allN
  apply D.exN
  let t := (Num.norm (IU823FO.V.last C)).up
  let h := Num.norm (IU823FO.V.last C.up)
  exact (stretchD (trialSizeD (Num.const _) (RV.const _) b.up.up k.up.up t) h).le
    (stretchD (stretchD (bothSizeD _ _ _ _ _ b.up.up k.up.up h) t) (Num.const _))

theorem share.base (a : share e d V B G l k j) (u : Agree B y k) :
    share e d V y G l k j := by
  intro t
  obtain ⟨h,q⟩ := a t
  have b := size_mono (trialR e V y k t) (trialR e V B k t) t
    (fun _ r => writes.change r (flip u))
  have z := size_mono (bothR e d V B G k j h) (bothR e d V y G k j h) h
    (fun _ r => ⟨writes.change r.1 u,r.2⟩)
  exact ⟨h,ll (ll (stretch_mono _ b) q) (stretch_mono _ (stretch_mono _ z))⟩

theorem sharePC (e d : N M) (V G : Real M) (l j : N M) :
    Check (bit (jump (jump V))) (fun i => share e d V (sample (lo i)) G l (hi i) j) := by
  let F (i t h : N M) :=
    testBound e d V (sample (lo i)) (sample (Cyl G j)) l (hi i) j t h
  have g := two_queries (A:=V) (F:=F)
    (boundPC e d (Digits.fixed (TLe.refl V)) (Digits.word ident.left.left.left)
      (Digits.word (kon (Cyl G j))) (kon l) ident.left.left.right (kon j)
      ident.left.right ident.right)
  apply g.congr
  intro i
  change share e d V _ _ _ _ _ ↔ _
  exact ⟨fun u => u.change (flip (sample_agrees G j)),fun u => u.change (sample_agrees G j)⟩

/-- The low part counts completed upcrossings. A nonzero high part
records a purchase after the lower threshold has been missed. -/
def advance (e d : N M) (V B G : Real M) (l j k p : N M) :=
  if hi p = 0 then
    if share e d V B G (S l) k j then p else cp (lo p) 1
  else if share e d V B G l k j then cp (S (lo p)) 0 else p

def account (e d : N M) (V B G : Real M) (l j k : N M) :=
  iter (cp 0 0) (advance e d V B G l j) k

theorem advanceD (e d : N M) (V G : Real M) (l j : N M) (b : RV C X)
    (k : Num C K₀) (p : Num C Q) :
    Num C (fun i => advance e d V (X i) G l j (K₀ i) (Q i)) :=
  Num.cond (p.hi.eq (Num.const _))
    (Num.cond (shareD _ _ _ _ _ _ b k) p (p.lo.cp (Num.const _)))
    (Num.cond (shareD _ _ _ _ _ _ b k) (p.lo.s.cp (Num.const _)) p)

theorem accountD (e d : N M) (V G : Real M) (l j : N M) (b : RV C X) (k : Num C K₀) :
    Num C (fun i => account e d V (X i) G l j (K₀ i)) := by
  apply Num.iter (s:=fun i => advance e d V (X i) G l j) (Num.const _) k
  exact advanceD _ _ _ _ _ _ b.up.up (Num.norm (IU823FO.V.last C)).up (Num.norm (IU823FO.V.last C.up))

theorem accountPC (e d : N M) (V G : Real M) (l j : N M) :
    Computes (bit (jump (jump V))) (fun i => account e d V (sample (lo i)) G l j (hi i)) := by
  apply loop (s:=fun i => advance e d V (sample (lo i)) G l j) ident.right (kon _)
  have f (a : N M) : Check (bit (jump (jump V)))
      (fun i => share e d V (sample (lo (lo i))) G a (lo (hi i)) j) :=
    ((sharePC e d V G a j).pre (ident.left.left.pair ident.right.left)).congr
      fun _ => by simp only [lo_cp,hi_cp]
  let p := @ident M (bit (jump (jump V)))
  exact (Check.eq p.right.right.right (kon _)).choose
    ((f (S l)).choose p.right.right (p.right.right.left.pair (kon _)))
    ((f l).choose (p.right.right.left.succ.pair (kon _)) p.right.right)

theorem advanceStep (e d : N M) (V B G : Real M) (l j : N M) : Step (advance e d V B G l j) :=
  fun k p => advanceD _ _ _ _ _ _ (RV.const _) k p

theorem account_zero (e d : N M) (V B G : Real M) (l j : N M) :
    account e d V B G l j 0 = cp 0 0 := iter_zero _ (advanceStep _ _ _ _ _ _ _)

theorem account_succ (e d : N M) (V B G : Real M) (l j k : N M) :
    account e d V B G l j (S k) = advance e d V B G l j k (account e d V B G l j k) :=
  iter_succ _ (advanceStep _ _ _ _ _ _ _) _

theorem account_agree (e d : N M) (V G : Real M) (l j : N M) (g : Agree B y k) :
    account e d V B G l j (S k) = account e d V y G l j (S k) := by
  have h (n : N M) : n ≤ S k → account e d V B G l j n = account e d V y G l j n := by
    apply D.ind (r:=fun i => i ≤ S k → account e d V B G l j i = account e d V y G l j i) _ _ _ n
    · let a := Num.norm (IU823FO.V.root M)
      exact (a.le (Num.const _)).imp
        ((accountD _ _ _ _ _ _ (RV.const _) a).eq (accountD _ _ _ _ _ _ (RV.const _) a))
    · intro _;rw [account_zero,account_zero]
    intro i ih hi
    have r := g.mono (ltS.mp (Sle.mp hi))
    have eq (q : N M) : share e d V B G q i j ↔ share e d V y G q i j :=
      ⟨fun u => u.base r,fun u => u.base (flip r)⟩
    rw [account_succ,account_succ,ih (ll (le_of_lt (next _)) hi)]
    simp only [advance,eq]
  exact h _ (refl _)

end CohenInternal

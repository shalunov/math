import CohenInternal.Patch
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

def combine (P : N M → N M → Real M → Prop) (n t : N M) (x : Real M) :=
  ∃ j, j < t ∧ P (cp n j) t x

theorem combine_stages (u : Stages y P) : Stages y (combine P) := by
  constructor
  · rintro n t x y q ⟨j,r,g⟩
    exact ⟨j,r,u.localAt _ _ _ _ q g⟩
  · rintro n t h q x ⟨j,r,g⟩
    exact ⟨j,tll r q,u.grow _ _ _ q _ g⟩
  unfold combine
  apply checkSome _ ident.right.left
  exact u.check (ident.left.left.pair ident.right) ident.left.right.left ident.left.right.right

theorem combine_price (u : Stages y P)
    (g : ∀ n t, stretch (size (P n t) t) (rankCost n) ≤ pow t) (n t : N M) :
    stretch (size (combine P n t) t) n ≤ pow t := by
  apply weighted_union (P:=fun j => P (cp n j) t) (fun _ => u.localAt _ _)
    (u.check ((kon n).pair ident.left) (kon t) ident.right) _ t
  intro j
  simpa only [rankCost,lo_cp,hi_cp] using g (cp n j) t

variable {F : N M → Real M → N M → Prop}

theorem upper_stages (u : Stages V P) (g : ∀ n, single (F n))
    (q : ∀ n i z, accepted P n i z → component e d V (F n) (S (rankCost n)) i z) :
    ∃ U, Stages (jump (jump V)) U ∧ (∀ n t, stretch (size (U n t) t) n ≤ pow t) ∧
      ∀ s, MartinLof (jump V) s → ∀ n j i, accepted P (cp n j) i s → ∃ t, U n t s := by
  obtain ⟨f,v,b⟩ := accepted_patch u
  have a := rejected_stages u v
  obtain ⟨c,w,r⟩ := reserve_cutoffs a
  have h := enlarge_stages a w
  have p (n t : N M) : stretch (size (enlarge (rejected P f) c n t) t) (rankCost n) ≤ pow t :=
    enlarge_price a w r (g n) (fun _ _ z => patch_component (q n) z) _
  refine ⟨_,combine_stages h,combine_price h p,?_⟩
  intro s rnd n j i x
  obtain ⟨m,z⟩ := b s rnd _ _ x
  obtain ⟨t,l⟩ := enlarge_hit c z
  exact ⟨plus (S j) t,j,tll (next _) (leP _ _),h.grow _ _ _ (leQ _ _) _ l⟩

theorem avoid_rows (u : Stages V P) (g : ∀ n, single (F n))
    (q : ∀ n i z, accepted P n i z → component e d V (F n) (S (rankCost n)) i z)
    (rnd : MartinLof (jump (jump V)) s) :
    ∃ m, ∀ n, m ≤ n → ∀ j i, ¬accepted P (cp n j) i s := by
  obtain ⟨U,p,a,b⟩ := upper_stages u g q
  obtain ⟨m,h⟩ := summable p a rnd
  refine ⟨m,fun n l j i r => ?_⟩
  obtain ⟨t,w⟩ := b s (random_down (le_jump _) rnd) n j i r
  exact h _ l t w

end CohenInternal

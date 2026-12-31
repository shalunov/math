import CohenInternal.Challenge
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

def shifted (P : N M → N M → Real M → Prop) (i : N M) :=
  P (cp (cp (S (lo (lo i))) (hi (lo i))) (hi i))

theorem shifted_stages (u : Stages V P) : Stages V (shifted P) :=
  ⟨fun _ _ => u.localAt _ _,fun _ _ _ => u.grow _ _ _,
    u.check ((ident.left.left.left.succ.pair ident.left.left.right).pair ident.left.right)
      ident.right.left ident.right.right⟩

theorem shifted_pick (P : N M → N M → Real M → Prop) (i : N M) (B : Real M) (w : N M) :
    picked (shifted P) i B w ↔ picked P (cp (S (lo i)) (hi i)) B w := by
  simp only [picked,shifted,hi_cp,lo_cp]

theorem shifted_single (g : ∀ n, single (picked P n)) (i : N M) :
    single (picked (shifted P) i) := fun B w v a b => g _ B w v
      ((shifted_pick _ _ _ _).mp a) ((shifted_pick _ _ _ _).mp b)

/-- The spare factor used for enlarging closed classes is charged to the
preceding level. This uses the original selection and the original L at n. -/
theorem reverse_avoid (u : Stages V P) (g : ∀ n, single (picked P n))
    (e d : N M) (rnd : MartinLof (jump (jump V)) s) :
    ∃ m, ∀ n, m ≤ n → ∀ j, ¬ challenge e d V P (cp n j) (plus n (S j)) s := by
  obtain ⟨m,t⟩ := committed_avoid (shifted_stages u) (shifted_single g) e d rnd
  refine ⟨S m,?_⟩
  intro n h j a
  rcases casesN n with rfl | ⟨p,rfl⟩
  · exact lt0 _ (Sle.mp h)
  apply t p (ltS.mp (Sle.mp h)) j
  obtain ⟨B,w,v,b,z,y⟩ := a
  rw [sp] at z
  refine ⟨B,w,v,?_,z,y⟩
  rwa [shifted_pick,lo_cp,hi_cp]

theorem reverse_on_outputs (u : Stages V P) (g : ∀ n, single (picked P n))
    (b : Runs e (join V s) B) (r : Runs d (join V s) G)
    (rnd : MartinLof (jump (jump V)) s) :
    ∃ m, ∀ n, m ≤ n → ∀ j w, picked P (cp n j) B w → InCyl G w →
      ¬ low e d V B G (plus n (S j)) (lo w) := by
  obtain ⟨m,a⟩ := reverse_avoid u g e d rnd
  refine ⟨m,?_⟩
  intro n l j w p y h
  have eq := y.same (sample_mem w)
  obtain ⟨t,c⟩ := Runs.prefix r (lo w)
  exact a n l j ⟨B,w,b,p,h.change eq,t,c.change eq⟩

theorem reverse_blank (u : Stages (Listing.blank M) P) (g : ∀ n, single (picked P n))
    (b : Runs e (join V s) B) (r : Runs d (join V s) G)
    (rnd : MartinLof (jump (jump V)) s) :
    ∃ m, ∀ n, m ≤ n → ∀ j w, picked P (cp n j) B w → InCyl G w →
      ¬ low e d V B G (plus n (S j)) (lo w) := by
  have h : TLe (Listing.blank M) V := by
    apply (kon 0).cong
    intro i
    unfold Listing.blank bit
    simp [M.empty_spec]
  exact reverse_on_outputs ⟨u.localAt,u.grow,Computes.trans h u.program⟩ g b r rnd

end CohenInternal

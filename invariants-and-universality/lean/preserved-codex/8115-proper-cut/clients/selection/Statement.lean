import CohenInternal.Selection
open IU823FO IU821FO IU8114 LeastPredecessor.Internal
open CohenInternal
universe u
example {M : Model.{u}} {B V s G : Real M} {e : N M}
    (v : Runs e (join V s) B) (rnd : MartinLof (jump (jump V)) s)
    (bad : ¬ TLe G (join (jump (jump V)) B)) (d l : N M) :
    ∃ j, ∀ j' ≥ j, ∃ m, ∀ k, m ≤ k → ∀ t, ∃ h,
      stretch (stretch (size (both e d V B G k j' t) t) l) h ≤
        stretch (size (LeastPredecessor.Internal.trial e V B k h) h) t :=
  failure_low v rnd bad d l
#check CohenInternal.failure_low
#print axioms CohenInternal.failure_low

example {M : Model.{u}} {B V s G : Real M} {e d : N M}
    {P : N M → N M → Real M → Prop}
    (u : FirstJump.Minima.Internal.Stages (RR.Internal.Listing.blank M) P)
    (g : ∀ n B w v,
      (∃ a, ∀ r, ∃ t, P (cp n (cp w (cp a r))) t B) →
      (∃ a, ∀ r, ∃ t, P (cp n (cp v (cp a r))) t B) → w = v)
    (b : Runs e (join V s) B) (r : Runs d (join V s) G)
    (rnd : MartinLof (jump (jump V)) s) :
    ∃ m, ∀ n, m ≤ n → ∀ j w,
      (∃ a, ∀ r, ∃ t, P (cp (cp n j) (cp w (cp a r))) t B) →
      InCyl G w → ¬ ∃ i, ∀ k, i ≤ k → ∀ t, ∃ h,
        stretch (stretch (size (both e d V B G k (lo w) t) t) (plus n (S j))) h ≤
          stretch (size (LeastPredecessor.Internal.trial e V B k h) h) t :=
  reverse_blank u g b r rnd

#check CohenInternal.reverse_blank
#print axioms CohenInternal.reverse_blank

example {M : Model.{u}} {B V s G : Real M} {e d : N M}
    {P : N M → N M → Real M → Prop}
    (u : FirstJump.Minima.Internal.Stages (RR.Internal.Listing.blank M) P)
    (b : Runs e (join V s) B) (r : Runs d (join V s) G)
    (rnd : MartinLof (jump (jump V)) s) :
    ∃ m, ∀ n, m ≤ n → ∀ j w,
      (∃ p, Machine.Smallest (fun p => ∀ r, ∃ t,
        P (cp (cp n j) (cp (lo p) (cp (hi p) r))) t B) p ∧ lo p = w) →
      InCyl G w → ¬ low e d V B G (plus n (S j)) (lo w) :=
  reverse_first u b r rnd

#check CohenInternal.first_effective
#check CohenInternal.reverse_first
#print axioms CohenInternal.first_effective
#print axioms CohenInternal.reverse_first

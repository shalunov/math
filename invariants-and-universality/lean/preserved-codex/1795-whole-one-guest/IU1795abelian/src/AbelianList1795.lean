import AbelianPrime1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Forcing
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary IU1795.Ordinary.Fourth IU1795.Ordinary.Weight
open IU1795.Ordinary.Normalize IU1795.Ordinary.Cauchy IU1795.Ordinary.Scalar
open IU1795.Ordinary.Banach IU1795.Ordinary.Density
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {κ θ : Cardinal.{u}}
  {s : Scene M B} {n : ℕ} {ρ : Assign S.{u}}
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

/-- The same scalar data serve the list. Each guest is chosen before
quantifying over its possible target hosts. -/
def Fml.abelianGuests (X l f a b p T H : Term B) : Fml B :=
  .both (.elementaryAbelian 2 T H)
    (.both (.allIndex fun q : ℕ => .imp (.atom q.Prime) (.elementaryAbelian q T H))
      (.allIn X fun y => .imp (.has (.tick (enumeration 2)) y) (.banach X l f a b p T H y)))

def Here.abelianGuests (s : Scene M B) (X l f a b p T H : S.{u}) :=
  Here.elementaryAbelian s 2 T H ∧
  (∀ q : ℕ, q.Prime → Here.elementaryAbelian s q T H) ∧
  ∀ y ∈ X, s.N.tick (enumeration 2) ∈ y → Here.banach s X l f a b p T H y

def Fml.printedAbelian (flag : Bool) (K H J : Term B) : Fml B :=
  .both (.cardinals flag K H J)
    (.existsV fun X => .existsV fun l => .existsV fun f => .existsV fun a =>
     .existsV fun b => .existsV fun p =>
       .both (.field X l f a b p) (.forallV fun T =>
         .imp (.hosts T K) (.imp (.short T J) (.abelianGuests X l f a b p T H))))

def Here.printedAbelian (s : Scene M B) (flag : Bool) (K H J : S.{u}) :=
  Here.cardinals s flag K H J ∧
  ∃ X ∈ s.V, ∃ l ∈ s.V, ∃ f ∈ s.V, ∃ a ∈ s.V, ∃ b ∈ s.V, ∃ p ∈ s.V,
    Here.field s X l f a b p ∧
    ∀ T ∈ s.V, Here.hosts s T K → Here.short s T J → Here.abelianGuests s X l f a b p T H

theorem Fml.printedAbelian_eq (flag : Bool) (K H J : Term B) :
    printedAbelian flag K H J = printed flag K H J := by
  simp only [printedAbelian,abelianGuests,abelian_eq,printed,oneGuest,guests]

theorem Here.printedAbelian_iff (flag : Bool) (K H J : S.{u}) :
    Here.printedAbelian s flag K H J ↔ Here.printed s flag K H J := by
  simp only [Here.printedAbelian,Here.abelianGuests,Here.abelian_iff,Here.printed,
    Here.oneGuest,Here.guests]

theorem Runs.printedAbelian (flag : Bool) {K H J : Term B} {k h j : S.{u}}
    (hk : Read s n ρ K k) (hh : Read s n ρ H h) (hj : Read s n ρ J j) :
    Runs s n ρ (.printedAbelian flag K H J) (Here.printedAbelian s flag k h j) := by
  rw [Fml.printedAbelian_eq,Here.printedAbelian_iff]
  exact Runs.printed flag hk hh hj

/-- Independent witness check through tag removal. Use the existing
internal presentation for the entire list, retaining its single image
for the Boolean, arbitrary prime and Banach applications. -/
theorem removeTagsAbelian {flag : Bool}
    (c : Frame s.V s.m) (choose : Selects s ((tagging B κ).test s))
    (ownJ : Own M (ord B (2 ^ κ))) (o : OneGuest M s.V κ θ)
    (initial : flag = true → SetInitial s.V (segment M θ)) :
    Here.printedAbelian s flag (segment M κ) (segment M θ) (segment M (2 ^ κ)) := by
  obtain ⟨_,L,v,_,all⟩ := o.2.2.2 s.N
  refine ⟨readCardinals o initial,_,L.inside,_,v.lt.1,_,v.rationalIn,_,v.add.1,
    _,v.mul.1,_,v.pow.1,readField v c,fun _ hT hosts sm => ?_⟩
  obtain ⟨Y,hY,fam,bound,t⟩ :=
    presentHosts c choose (s.internal (s.ordinal _ ownJ)) hT hosts sm
  have w := all Y (readFamily hY |>.mp fam) bound
  exact ⟨t.abelian (readsAbelianPrime w.1),
    fun q hq => t.abelian (readsAbelianPrime (w.2.1 q hq)),
    fun _ i l => t.real ((readGuests v w).2 _ i l)⟩

/-- At q = 2 the same graph also explicitly commutes. -/
theorem booleanClause {X l f a b p T H : S.{u}}
    (w : Here.abelianGuests s X l f a b p T H) : Here.elementaryAbelian s 2 T H :=
  w.1

/-- This implication works for every prime, including every odd prime.
Period alone is never used to infer commutation. -/
theorem primeClause {X l f a b p T H : S.{u}}
    (w : Here.abelianGuests s X l f a b p T H) (q : ℕ) (hq : q.Prime) :
    Here.elementaryAbelian s q T H := w.2.1 q hq

theorem banachClause {X l f a b p T H : S.{u}}
    (w : Here.abelianGuests s X l f a b p T H) (y : S.{u})
    (hy : y ∈ X) (gt : s.N.tick (enumeration 2) ∈ y) :
    Here.banach s X l f a b p T H y := w.2.2 y hy gt

end IU1795.Forcing
end

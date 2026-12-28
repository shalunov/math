import IU1712Readings
/-! Pair the two readings at one actual successor ordinal. The continuum
comparison is over every infinite cardinal of either extension. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 3500000
noncomputable section
universe u
namespace IU1712.Pairing
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
open MixedBV.Ground.Relative.Native Signed Fusion
variable {M N K D L V T E J₀ J₁ a r s v : ZFSet.{u}}
variable {P Q : InternalForcing M} {G : Set P.Conditions} {H : Set Q.Conditions}

def IsInfiniteCardinal (N r : ZFSet.{u}) := r ∈ N ∧ Relative.Infinite N r

def SameContinuum (M N K D V : ZFSet.{u}) :=
  ∀ r, IsInfiniteCardinal N r ∨ IsInfiniteCardinal K r →
    IsInfiniteCardinal M r ∧ IsInfiniteCardinal N r ∧ IsInfiniteCardinal K r ∧
    ∃ t ∈ M, Initial M t ∧ t ∈ N ∧ t ∈ K ∧ Initial N t ∧ Initial K t ∧
      PowerSize N r t ∧ PowerSize K r t ∧
      (∀ x ∈ N, Initial N x → (PowerSize N r x ↔ x = t)) ∧
      (∀ x ∈ K, Initial K x → (PowerSize K r x ↔ x = t)) ∧
      (RangeAt D V r → ¬ GCHAt N r ∧ ¬ GCHAt K r)

theorem shared_continuum (B : GroundZF M) (ht : Height M) (g : Generic P G) (k : Generic Q H)
    (p : Preserves M (extension P G)) (q : Preserves M (extension Q H))
    (u : ∀ r ∈ extension P G, Relative.Infinite (extension P G) r →
      Powers (extension P G) D V r)
    (w : ∀ r ∈ extension Q H, Relative.Infinite (extension Q H) r →
      Powers (extension Q H) D V r) : SameContinuum M (extension P G) (extension Q H) D V := by
  intro r h
  obtain ⟨rm,i,t,tm,j,a,b,c,d,e⟩ := Stock.pairedPower B ht g k p q h (u r) (w r)
  have l := ground_subset_extension P (B.basic.checkFragment P) g
  have m := ground_subset_extension Q (B.basic.checkFragment Q) k
  exact ⟨⟨rm,i⟩,⟨l rm,(p.1 _ rm).mp i.1,i.2⟩,⟨m rm,(q.1 _ rm).mp i.1,i.2⟩,
    _,tm,j,l tm,m tm,(p.1 _ tm).mp j,(q.1 _ tm).mp j,a,b,c,d,e⟩

structure VerifiedAt (B : GroundZF M) (P : InternalForcing M) (G : Set P.Conditions)
    (a D L V s v : ZFSet.{u}) : Prop where
  index : AlephAt (extension P G) a L
  nonfixed : ¬ Fixed (extension P G) L
  successor : Next (extension P G) L s
  strongLimit : StrongLimit (extension P G) L
  sch : PowerSize (extension P G) L s
  failures : ∀ x ∈ L, ∃ r ∈ L, x ∈ r ∧ Relative.Infinite (extension P G) r ∧ ¬ GCHAt (extension P G) r
  powers : ∀ r ∈ extension P G, Relative.Infinite (extension P G) r → Powers (extension P G) D V r
  ordinary : NamedMinimum B P G .ordinary L {∅}
  forest : NamedMinimum B P G .forest L {∅}
  valency : NamedMinimum B P G .valency L v
  bipartite : NamedMinimum B P G .bipartite L v

structure Comparison (B : GroundZF M) (P Q : InternalForcing M)
    (G : Set P.Conditions) (H : Set Q.Conditions) (a D L V s : ZFSet.{u}) : Prop where
  groundNext : Next M L s
  sameContinuum : SameContinuum M (extension P G) (extension Q H) D V
  continued : VerifiedAt B P G a D L V s {∅}
  stopped : VerifiedAt B Q H a D L V s s
  different : extension P G ≠ extension Q H
  noValencyOne : ¬ Minimum (extension Q H) .valency L {∅}
  noBipartiteOne : ¬ Minimum (extension Q H) .bipartite L {∅}

theorem verify_at (B : GroundZF M) (g : Generic P G) (lm : L ∈ M)
    (one : ({∅} : ZFSet.{u}) ∈ L) (al : a ∈ L)
    (idx : AlephAt (extension P G) a L) (vm : v ∈ M)
    (inf : ¬ FiniteOrdinal D) (scale : Scale (extension P G) D L V)
    (pr : ∀ r ∈ extension P G, Relative.Infinite (extension P G) r →
      Powers (extension P G) D V r)
    (m : Reading (extension P G) L s v) : VerifiedAt B P G a D L V s v := by
  have W := generic_space B g
  have l := ground_subset_extension P (B.basic.checkFragment P) g lm
  exact ⟨idx,nonfixed W l al idx,m.successor,m.strongLimit,m.sch,
    cofinal_failures W l scale inf pr,pr,name_minimum B g lm (P.down lm one) m.ordinary,
    name_minimum B g lm (P.down lm one) m.forest,name_minimum B g lm vm m.valency,
    name_minimum B g lm vm m.bipartite⟩

theorem compare (B : GroundZF M) (ht : Height M) (h : Hyp M D L)
    (idx : AlephAt M a L) (al : a ∈ L) (one : ({∅} : ZFSet.{u}) ∈ L)
    (inf : ¬ FiniteOrdinal D) (g : Generic P G) (k : Generic Q H)
    (p : Preserves M (extension P G)) (q : Preserves M (extension Q H))
    (l : Scale (extension P G) D L V) (m : Scale (extension Q H) D L V)
    (j : Table (extension P G) D L V ∅ T E J₀) (y : Table (extension Q H) D L V D T E J₁)
    (u : ∀ r ∈ extension P G, Relative.Infinite (extension P G) r →
      InfinitePart (extension P G) D V J₀ r {∅})
    (w : ∀ r ∈ extension Q H, Relative.Infinite (extension Q H) r →
      InfinitePart (extension Q H) D V J₁ r {∅})
    (x : SingularPart (extension P G) J₀ L {∅})
    (z : SingularPart (extension Q H) J₁ L {∅}) :
    ∃ s ∈ M, Comparison B P Q G H a D L V s := by
  have W := ground_space P B
  have inc := ground_subset_extension P (B.basic.checkFragment P) g
  have sub := ground_subset_extension Q (B.basic.checkFragment Q) k
  have ia := aleph_preserved W h.bound inc p idx
  have ib := aleph_preserved W h.bound sub q idx
  have nf := nonfixed (generic_space B g) (inc h.bound) al ia
  have nf' := nonfixed (generic_space B k) (sub h.bound) al ib
  obtain ⟨s,sg,left⟩ := continued nf (none_selected (delta_lt h) j) x
  obtain ⟨t,th,right⟩ := stopped nf' (all_selected m y) z
  obtain rfl := Stock.compareNext ht p q sg th left.successor right.successor
  have sm := no_new_ordinals ht sg left.successor.2.1.1
  have nm := (p.next P.down sm).mpr left.successor
  have lpr := fun r rm ir => powers (u r rm ir)
  have rpr := fun r rm ir => powers (w r rm ir)
  have noV := no_singleton (generic_space B k) th right.successor one right.valency
  have noB := no_singleton (generic_space B k) th right.successor one right.bipartite
  exact ⟨_,sm,nm,shared_continuum B ht g k p q lpr rpr,
    verify_at B g h.bound one al ia (P.down h.bound one) inf l lpr left,
    verify_at B k h.bound one al ib sm inf m rpr right,
    fun e => noV (e ▸ left.valency),noV,noB⟩

end IU1712.Pairing
end

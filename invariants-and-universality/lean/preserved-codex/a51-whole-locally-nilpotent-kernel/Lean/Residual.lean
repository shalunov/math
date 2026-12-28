module

public import Thin

/-!
The 19280-symbol coloring on the final residual. We contract points
only after counting fast paths in a fixed symbol fiber.
-/
@[expose] public section
noncomputable section
namespace Weiss.Ordered

open Classical Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
    {D : Alphabet G} {A B V : Set X} {e : ℤ} {q k n : ℕ} {x y : X}

def moves (D : Alphabet G) := Prod.fst '' D

def returns (D : Alphabet G) (n : ℕ) := {g | Word D n 0 g}

theorem moveTest (t : Test D) : Test (moves D) := by
  refine ⟨t.fin.image _,⟨1,t.one,rfl⟩,?_⟩
  rintro _ ⟨g,u,rfl⟩
  exact ⟨_,t.inv u,rfl⟩

theorem returnTest (t : Test D) (n : ℕ) : Test (returns D n) := by
  have sub : returns D n ⊆ moves (D^n) := fun _ h => ⟨_,h,rfl⟩
  refine ⟨((moveTest (t.pow _)).fin.subset sub),(Word.one _).longer t (by omega),?_⟩
  intro g hg
  have u := (show Word D n 0 g from hg).inv t
  rwa [neg_zero] at u

theorem Arc.step (h : Arc D e x y) : Step (moves D) x y := by
  obtain ⟨g,w,rfl⟩ := h
  rw [Word,pow_one] at w
  exact ⟨g,⟨_,w,rfl⟩,rfl⟩

variable [MeasurableSpace X] {P Q : Tile G X}

def Link (S : Set G) (Q : Tile G X) (A : Set X) (z w : X) :=
  z ≠ w ∧ ∃ x ∈ A, Q.cut x = z ∧ ∃ y ∈ A, Step S x y ∧ Q.cut y = w

theorem linkBound {S : Set G} (hs : Test S) (h : ∀ z, {x | x ∈ A ∧ Q.cut x = z}.ncard ≤ n)
    (z : X) : AtMost {w | Link S Q A z w} (S.ncard * n) := by
  let U := {x | x ∈ A ∧ Q.cut x = z}
  have f : U.Finite := (Q.bound z).1.subset (fun _ a => a.2)
  let a (p : G × X) := Q.cut (p.1 • p.2)
  have u : {w | Link S Q A z w} ⊆ a '' (S ×ˢ U) := by
    rintro w ⟨_,x,hx,ez,_,_,⟨g,hg,rfl⟩,eq⟩
    exact ⟨(g,x),⟨hg,hx,ez⟩,eq⟩
  apply AtMost.sub _ u
  refine ⟨(hs.fin.prod f).image _, (ncard_image_le (hs.fin.prod f)).trans ?_⟩
  rw [ncard_prod]
  exact Nat.mul_le_mul_left _ (h z)

variable [Countable G] [StandardBorelSpace X]

theorem linkGraph (ha : BorelAction G X) (ma : MeasurableSet A) {S : Set G} (hs : Test S)
    (h : ∀ z, {x | x ∈ A ∧ Q.cut x = z}.ncard ≤ n) : LocalGraph (Link S Q A) := by
  refine ⟨?_,fun z u => u.1 rfl,fun z => (linkBound hs h z).1,?_⟩
  · rintro z w ⟨u,x,hx,v,y,hy,r,a⟩
    exact ⟨u.symm,y,hy,a,x,hx,r.symm hs,v⟩
  intro U mu
  let e (g d : G) (z : X) := g • z ∈ A ∧ Q.cut (g • z) = z ∧ d ∈ S ∧
    d • g • z ∈ A ∧ z ≠ Q.cut (d • g • z) ∧ Q.cut (d • g • z) ∈ U
  have m (g d : G) : Borel (e g d) := by
    have u : Measurable fun z => d • g • z := (ha d).comp (ha g)
    exact Borel.and (ha g ma)
      ((borel_equal.pull (Q.measurable.comp (ha g)) measurable_id).and
        ((borel_const _).and (Borel.and (u ma)
          ((borel_equal.pull measurable_id (Q.measurable.comp u)).not.and
            ((Q.measurable.comp u) mu)))))
  refine (borel_ex fun g => borel_ex (m g)).congr ?_
  intro z
  constructor
  · rintro ⟨g,d,hx,r,l,hy,v,c⟩
    exact ⟨_,c,v,_,hx,r,_,hy,⟨d,l,rfl⟩,rfl⟩
  rintro ⟨w,c,v,x,hx,r,y,hy,⟨d,l,rfl⟩,rfl⟩
  have u := Q.near x
  rw [r] at u
  obtain ⟨g,_,rfl⟩ := u.flip
  exact ⟨g,d,hx,r,l,hy,v,c⟩

def finalCount (D : Alphabet G) (H : ℕ) := (moves D).ncard * (1+8*H) + 1

theorem contraction (ha : BorelAction G X) (ma : MeasurableSet A)
    (t : Test D) (ne : e ≠ 0) (Q : Tile G X)
    (keep : Q.Keeps (returns D (radiusFor (finalCount D n))) A)
    (proper : ∀ x ∈ A, ∀ y ∈ A, Arc D e x y → Q.cut x ≠ Q.cut y)
    (count : ∀ z, {x | x ∈ A ∧ Q.cut x = z}.ncard ≤ 1+8*n) :
    Colorable (Arc D e) A 20 := by
  have hs := moveTest t
  have z (x : X) (_ : x ∈ (univ : Set X)) :
      {y | y ∈ univ ∧ Link (moves D) Q A x y}.ncard ≤ (moves D).ncard * (1+8*n) :=
    ((linkBound hs count x).sub (fun _ h => h.2)).2
  obtain ⟨c,hc,ok⟩ := (linkGraph ha ma hs count).color MeasurableSet.univ z
  let f (x : X) : Fin (finalCount D n) := c (Q.cut x)
  have mf : Fibers f := (show Fibers c from hc).comp Q.measurable
  have u : Agrees D A (radiusFor (finalCount D n)) f := fun x hx g h hy =>
    congrArg c (keep x hx _ hy ⟨g,h,rfl⟩)
  obtain ⟨v,hv,s⟩ := reduceColor ha ma t ne mf u
  refine ⟨v,hv,fun x hx y hy a => s x hx y hy ⟨a,?_⟩⟩
  exact ok _ (mem_univ _) _ (mem_univ _) ⟨proper _ hx _ hy a,x,hx,rfl,y,hy,a.step,rfl⟩

namespace Board

variable (b : Board D A q P Q)

omit [Countable G] [StandardBorelSpace X] in
include b in
theorem separate (t : Test D) (pos : 0 < q) (sign : e = 1 ∨ e = -1)
    (hx : x ∈ A) (hy : y ∈ A) (edge : Arc D e x y) :
    Q.cut x ≠ Q.cut y := by
  intro eq
  obtain ⟨g,u,rfl⟩ := edge
  have h0 : InRange q 0 := by unfold InRange;omega
  have he : InRange q (0+e) := by unfold InRange;omega
  have w := b.shift x hx g e (u.longer t (by omega)) hy 0 h0 he
  have r := b.row x hx _ hy 1 0 ((Word.one _).longer t (by omega))
    (by rwa [one_smul,one_smul]) 0 h0
  have := b.distinct x hx 0 _ h0 he (r.trans w)
  omega

variable {b : Board D A q P Q} {N : Names b.R X} (p : b.Peak N)

omit [Countable G] [StandardBorelSpace X] in
def Peak.ranked (t : Test D) (mv : MeasurableSet V) (sub : V ⊆ A)
    (points : ∀ x ∈ V, p.points e x) : Ranked b V e where
  sub := sub
  meas := mv
  rank := p.rank
  borel := p.rankBorel
  bound := N.size * (q+1)
  bounded := p.rankBound
  same := fun _ hx _ _ => p.rankSame (sub hx)
  lower := by
    intro x hx g w hy
    have a := w.inv t
    rw [neg_neg] at a
    have h := p.rises (sub hy) a (by rw [inv_smul_smul];exact sub hx) (points _ hy)
    rwa [inv_smul_smul] at h

theorem rankedColor (ha : BorelAction G X) (t : Test D)
    (first : P.Keeps (returns D (radiusFor (alphabetSize D))) A)
    (second : Q.Keeps (returns D (radiusFor (finalCount D P.size))) A)
    (pos : 0 < q) (endCost : Q.size ≤ 2^q)
    (r : Ranked b V e) (sign : e = 1 ∨ e = -1) :
    Colorable (Arc D e) V (20*(4+20)) := by
  have ne : e ≠ 0 := by omega
  obtain ⟨f,mf,part,bal⟩ := r.assign ha t (symbols_pos D)
  have u : Agrees D V (radiusFor (alphabetSize D)) f :=
    fun x hx g w hy => part _ hx _ hy (first _ (r.sub hx) _ (r.sub hy) ⟨g,w,rfl⟩)
  apply useFiber ha r.meas t ne mf u
  intro c
  have m := r.meas.inter (mf c)
  have ss : {x | Fast D (-e) (V ∩ {x | f x = c}) q 0 x} ⊆ A :=
    fun _ h => r.sub (Fast.start h).1
  apply revColor t
  apply splitFast ha m t (neg_ne_zero.mpr ne) q
  apply revColor t
  rw [neg_neg]
  refine contraction ha (fast_borel ha m D (-e) q 0) t ne Q (n := P.size)
    (fun x hx y hy => second _ (ss hx) _ (ss hy)) ?_ (thin t bal endCost c)
  exact fun _ hx _ hy => b.separate t pos (by omega) (ss hx) (ss hy)

theorem orderedColor (ha : BorelAction G X) (t : Test D)
    (first : P.Keeps (returns D (radiusFor (alphabetSize D))) A)
    (second : Q.Keeps (returns D (radiusFor (finalCount D P.size))) A)
    (pos : 0 < q) (endCost : Q.size ≤ 2^q)
    (mv : MeasurableSet V) (sub : V ⊆ A) (away : ∀ x ∈ V, ¬p.atCenter x) :
    Colorable (Arc D 1) V (480+480) := by
  let U (e : ℤ) := V ∩ {x | p.points e x}
  have m (e : ℤ) : MeasurableSet (U e) := mv.inter (p.pointBorel _)
  have c (e : ℤ) (s : e = 1 ∨ e = -1) : Colorable (Arc D e) (U e) 480 :=
    rankedColor ha t first second pos endCost
      (p.ranked t (m e) (fun _ h => sub h.1) (fun _ h => h.2)) s
  apply restrictColor (joinColor (m 1) (c 1 (.inl rfl)) (revColor t (c (-1) (.inr rfl))))
  intro x hx
  rcases lt_or_gt_of_ne (show (p.index x).val ≠ 0 from away x hx) with h|h
  · exact .inr ⟨hx,.inr ⟨rfl,h⟩⟩
  exact .inl ⟨hx,.inl ⟨rfl,h⟩⟩

include b in
theorem residual (ha : BorelAction G X) (ma : MeasurableSet A) (t : Test D)
    (first : P.Keeps (returns D (radiusFor (alphabetSize D))) A)
    (second : Q.Keeps (returns D (radiusFor (finalCount D P.size))) A)
    (pos : 0 < q) (endCost : Q.size ≤ 2^q)
    (room : 4*(q*(P.size*(D.ncard+1)^(3*q)))*alphabetSize D ≤ alphabetSize D^q) :
    Colorable (Arc D 1) A 19280 := by
  obtain ⟨N⟩ := names ha b.fin
  obtain ⟨p⟩ := b.peak N
  obtain ⟨u,mu,part,ex⟩ := Board.assign p ha ma t (symbols_pos D) pos room
  have w : Agrees D A (radiusFor (alphabetSize D)) u :=
    fun _ hx g h hy => part _ hx _ hy (first _ hx _ hy ⟨g,h,rfl⟩)
  refine useFiber (k := 964) ha ma t (by decide : (1:ℤ) ≠ 0) mu w (fun c => ?_)
  have m := ma.inter (mu c)
  apply splitFast (k := 960) ha m t (by decide) q
  exact orderedColor p ha t first second pos endCost (fast_borel ha m D 1 q 0)
    (fun _ h => (Fast.start h).1) (ex c)

end Board
end Weiss.Ordered
end
end

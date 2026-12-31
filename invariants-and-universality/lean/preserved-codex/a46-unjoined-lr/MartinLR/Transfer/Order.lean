import MartinLR.Transfer.Projection

/-! Least elements of compact sets in an internal well-order of bit
positions. The order can list all the bits of an earlier row before any
bit of a later row. Only model-definable subclasses are minimized. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


structure BitOrder (M : Model.{u}) where
  lt : N M → N M → Prop
  definable : SeqDef M lt
  ir : ∀ i, ¬lt i i
  trans : ∀ {i j k}, lt i j → lt j k → lt i k
  linear : ∀ i j, i = j ∨ lt i j ∨ lt j i
  least : ∀ {P : N M → Prop}, LocalPred M P → (∃ i, P i) →
    ∃ i, P i ∧ ∀ j, lt j i → ¬ P j

namespace BitOrder
variable {o : BitOrder M} {E : Real M → Prop} {L : N M → Prop}
variable {n i j : N M} {a b : Real M} {I : Γ → N M} {X : Γ → Real M}

def Lower (o : BitOrder M) (i j : N M) := i = j ∨ o.lt i j
def Beats (o : BitOrder M) (i : N M) (a b : Real M) :=
  (∀ j, o.lt j i → bit a j = bit b j) ∧ bit a i = 0 ∧ bit b i = 1
def Earlier (o : BitOrder M) (a b : Real M) := ∃ i, o.Beats i a b
def Minimum (o : BitOrder M) (E : Real M → Prop) (a : Real M) :=
  E a ∧ ∀ b, E b → ¬o.Earlier b a
def Best (o : BitOrder M) (E : Real M → Prop) (i : N M) (a : Real M) :=
  E a ∧ ∀ b, E b → ∀ j, o.Lower j i → ¬o.Beats j b a

theorem lower_trans {k : N M} (u : o.Lower i j) (v : o.Lower j k) : o.Lower i k := by
  rcases u with rfl|u
  · exact v
  rcases v with rfl|v
  · exact .inr u
  exact .inr (o.trans u v)

theorem down (w : o.Best E i a) (u : o.Lower j i) : o.Best E j a :=
  ⟨w.1,fun b r k h => w.2 b r k (lower_trans h u)⟩

theorem bestD (o : BitOrder M) (d : Region M E) (i : Num A I) (a : RV A X) :
    D A (fun z => o.Best E (I z) (X z)) := by
  apply (d a).and
  apply allR
  let b := RV.view (V.last A)
  apply (d b).imp
  apply D.allN
  let j := Num.norm (V.last A.up)
  apply ((j.eq i.up.up).or (o.definable j i.up.up)).imp
  apply D.neg
  refine D.and ?_ (((bitD b.up j).eq (Num.const _)).and
    ((bitD a.up.up j).eq (Num.const _)))
  apply D.allN
  let k := Num.norm (V.last A.up.up)
  exact (o.definable k j.up).imp ((bitD b.up.up k).eq (bitD a.up.up.up k))

theorem compare_at (o : BitOrder M) (a b : Real M) (i : N M) (ne : bit a i ≠ bit b i) :
    ∃ j, o.Lower j i ∧ (o.Beats j a b ∨ o.Beats j b a) := by
  have d : LocalPred M (fun k => bit a k ≠ bit b k) :=
    fun k => ((bitD (RV.const _) k).eq (bitD (RV.const _) k)).neg
  obtain ⟨j,v,f⟩ := o.least (P:=fun k => bit a k ≠ bit b k) d ⟨i,ne⟩
  have w : o.Lower j i := by
    rcases o.linear j i with l|l|l
    · exact .inl l
    · exact .inr l
    exact (f i l ne).elim
  have e (k) (l : o.lt k j) : bit a k = bit b k := not_not.mp (f _ l)
  refine ⟨j,w,?_⟩
  rcases bit_cases a j with l|l
  · exact .inl ⟨e,l,(bit_cases _ _).resolve_left (fun h => v (l.trans h.symm))⟩
  exact .inr ⟨fun k u => (e k u).symm,(bit_cases _ _).resolve_right (fun h => v (l.trans h.symm)),l⟩

theorem agree_best (x : o.Best E i a) (y : o.Best E i b) : bit a i = bit b i := by
  apply Classical.byContradiction
  intro h
  obtain ⟨j,v,t⟩ := o.compare_at a b i h
  exact t.elim (y.2 a x.1 j v) (x.2 b y.1 j v)

theorem Minimum.best (x : o.Minimum E a) (i) : o.Best E i a :=
  ⟨x.1,fun b e j _ h => x.2 b e ⟨j,h⟩⟩

theorem Minimum.unique (x : o.Minimum E a) (y : o.Minimum E b) : a = b :=
  Real.by_bit fun i => agree_best (x.best i) (y.best i)

/-- Finitely many requested coordinates have a simultaneous optimizer,
even if the numbering of coordinates scrambles the ordinal order. -/
theorem finite_best (o : BitOrder M) (d : Region M E) (e : ∃ a, E a)
    (l : LocalPred M L) (u : ∀ i, L i → ∃ a, o.Best E i a) (n : N M) :
    ∃ a, E a ∧ ∀ i, i < n → L i → o.Best E i a := by
  apply D.ind (r:=fun n => ∃ a, E a ∧ ∀ i, i < n → L i → o.Best E i a) _ _ _ n
  · apply D.exR
    let a := RV.view (V.last (base M))
    apply (d a).and
    apply D.allN
    let j := Num.norm (V.last (base M).up)
    exact (j.lt (Num.norm (V.root M)).up.up).imp ((l j).imp (bestD o d j a.up))
  · obtain ⟨a,f⟩ := e
    exact ⟨a,f,fun i v => (lt0 i v).elim⟩
  rintro n ⟨a,f,h⟩
  by_cases b : L n ∧ ∀ i, i < n → L i → o.Lower i n
  · obtain ⟨r,w⟩ := u n b.1
    refine ⟨r,w.1,fun i k p => ?_⟩
    rcases ltS.mp k with rfl|v
    · exact w
    exact down w (b.2 i v p)
  refine ⟨a,f,fun i k p => ?_⟩
  rcases ltS.mp k with rfl|v
  · apply Classical.byContradiction; intro q
    refine b ⟨p,fun j hj r => ?_⟩
    rcases o.linear j i with v|v|v
    · exact .inl v
    · exact .inr v
    exact (q (down (h j hj r) (.inr v))).elim
  exact h i v p

def Match (o : BitOrder M) (E : Real M → Prop) (L : N M → Prop) (n : N M) (a : Real M) :=
  ∀ i, i < n → L i → ∀ b, o.Best E i b → bit a i = bit b i

theorem matchD (o : BitOrder M) (d : Region M E) (l : LocalPred M L) :
    ChoiceDef M (o.Match E L) := by
  intro Γ A I X n a
  apply D.allN
  let i := Num.norm (V.last A)
  apply (i.lt n.up).imp
  apply (l i).imp
  apply allR
  let b := RV.view (V.last A.up)
  exact (bestD o d i.up b).imp ((bitD a.up.up i.up).eq (bitD b i.up))

theorem realize (o : BitOrder M) (d : Region M E) (c : Closed E) (e : ∃ a, E a)
    (l : LocalPred M L) (u : ∀ i, L i → ∃ a, o.Best E i a) :
    ∃ a, E a ∧ ∀ i, L i → ∀ b, o.Best E i b → bit a i = bit b i := by
  let P := fun n a => ¬(Touch E n a ∧ o.Match E L n a)
  have v : ChoiceDef M P := fun n a => ((touchD d n a).and (o.matchD d l n a)).neg
  have loc (n) : Local n (P n) := by
    rintro a b h q ⟨⟨s,r,w⟩,k⟩
    exact q ⟨⟨s,r,fun i t => (h i t).trans (w i t)⟩,fun i t j y f =>
      (h i t).trans (k i t j y f)⟩
  have mono (m n) (k : m ≤ n) (a) : P m a → P n a := by
    rintro g ⟨⟨s,r,w⟩,p⟩
    exact g ⟨⟨s,r,w.mono k⟩,fun i t => p i (tll t k)⟩
  apply Classical.byContradiction; intro b
  have all (a) : ∃ n, P n a := by
    apply Classical.byContradiction; intro z
    have w (n) : Touch E n a ∧ o.Match E L n a :=
      not_not.mp (fun r => z ⟨n,r⟩)
    exact b ⟨a,c _ (fun n => (w n).1),fun i => (w (S i)).2 i (next _)⟩
  obtain ⟨n,h⟩ := bounded_stage v loc mono all
  obtain ⟨a,w,g⟩ := o.finite_best d e l u n
  exact h a ⟨⟨a,w,fun _ _ => rfl⟩,fun i t j _ y => agree_best (g i t j) y⟩

theorem initial (o : BitOrder M) (d : Region M E) (c : Closed E) (e : ∃ a, E a)
    (l : LocalPred M L) (s : ∀ i j, o.lt j i → L i → L j)
    (u : ∀ i, L i → ∃ a, o.Best E i a) :
    ∃ a, E a ∧ ∀ b, E b → ∀ i, L i → ¬o.Beats i b a := by
  obtain ⟨a,r,v⟩ := o.realize d c e l u
  refine ⟨a,r,fun b h i t q => ?_⟩
  obtain ⟨y,w⟩ := u i t
  exact w.2 b h i (.inl rfl) ⟨fun j p =>
    (q.1 j p).trans (v j (s i j p t) y (down w (.inr p))),q.2.1,
    (v i t y w).symm.trans q.2.2⟩

theorem best_exists (o : BitOrder M) (d : Region M E) (c : Closed E) (e : ∃ a, E a)
    (i : N M) : ∃ a, o.Best E i a := by
  apply Classical.byContradiction; intro no
  let P := fun j => ¬ ∃ a, o.Best E j a
  have v : LocalPred M P := by
    intro Γ A I j
    apply D.neg; apply D.exR
    exact bestD o d j.up (RV.view (V.last _))
  obtain ⟨j,r,z⟩ := o.least (P:=P) v ⟨i,no⟩
  obtain ⟨a,w,g⟩ := o.initial (L:=fun k => o.lt k j) d c e
    (fun k => o.definable k (Num.const _)) (fun _ _ b y => o.trans b y)
    (fun k h => not_not.mp (z k h))
  apply r
  by_cases b : ∃ x, E x ∧ o.Beats j x a
  · obtain ⟨x,h,f⟩ := b
    refine ⟨x,h,fun y t k l v => ?_⟩
    rcases l with rfl|l
    · exact nz (v.2.2.symm.trans f.2.1)
    exact g y t k l ⟨fun i q => (v.1 i q).trans (f.1 i (o.trans q l)),
      v.2.1,(f.1 k l).symm.trans v.2.2⟩
  refine ⟨a,w,fun x h k l t => ?_⟩
  rcases l with rfl|l
  · exact b ⟨x,h,t⟩
  exact g x h k l t

theorem minimum_exists (o : BitOrder M) (d : Region M E) (c : Closed E) (e : ∃ a, E a) :
    ∃ a, o.Minimum E a := by
  obtain ⟨a,r,k⟩ := o.initial (L:=fun _ => True) d c e
    (fun _ => (D.no _).neg.congr fun _ => ⟨fun _ => trivial,fun _ h => h⟩)
    (fun _ _ _ _ => trivial) (fun i _ => o.best_exists d c e i)
  exact ⟨a,r,fun b h ⟨i,t⟩ => k b h i trivial t⟩

end BitOrder
end MartinLR.Transfer


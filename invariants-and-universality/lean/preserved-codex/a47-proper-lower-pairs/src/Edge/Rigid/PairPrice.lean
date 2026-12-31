import Edge.Rigid.Reserve
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge.Rigid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w q r x y z : N M} {a b c f o : Fn M}
variable {p p' : Γ → N M}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
open Directed.Product Directed.Product.Letter Directed.Product.PrimeRow
set_option maxHeartbeats 75000
set_option maxRecDepth 3000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid FirstJump.Internal.Estimates
open FirstJump.Transfer.Internal (plus_eq)
variable {op D₀ : N M → N M → N M}
variable {F G H J : N M → N M → N M}
open Directed.Tensor
variable {T : N M → N M → N M} {u v : Fn M} {B R Z : Real M}
variable {P Q : N M}
variable {U V W : Γ → M.obj} {I₁ I₂ I₃ I₄ I₅ I₆ : Γ → N M}

open Directed.Design
open RR.Internal.Reading
open FirstJump.Scalar.Internal (NonDyadic random_nondyadic)
variable {X Y E O L : Real M} {α : Fn M}
variable {x₀ y₀ z₀ : Γ → Real M}
set_option maxHeartbeats 300000

open Directed
variable {E₀ : Real M → Prop}
structure Strip (d n : N M) (a : Fn M) : Prop where
  inside : Inside a
  bound : ∀ x, x < d → a x < n
  inj : ∀ x y, x < d → y < d → a x = a y → x = y

theorem strip {P : N M} (u : P < n) (d : N M) : Strip d (n*d) (Letter.pack d P) :=
  ⟨graph_exists (packD d (Num.const _) (Num.norm (V.root M))),fun _ a => packed u a,
   fun _ _ a b l => (pack_inj a b l).2⟩

theorem count_price (v : 0 < n) (u : Strip d n a) (h : Inside f) (p : ∀ x, f x ≤ 1)
    (s : Thin E₀ k) (z : ∀ x, x < d → 0 < f x → ∀ X, Directed.Product.part X n = a x → E₀ X) :
    pow k * sigma d f ≤ 2*n := by
  let U := Classical.choice (ticket_exists v)
  have H := copies_card (ixDef h d) (ixCard h p d) U.width
  let L := fun x => U.rep (a (hi x)) (lo x)
  have b : pow k * (U.width * sigma d f) ≤ pow U.depth := by
    apply cover_count (t:=U.depth) (L:=L) (pileD (R:=fun _ => selectIx d f)
      (fun _ i => ixDef h d i) (Num.const _) ·) H
      (fun x => U.repD ((FnV.fixed u.inside).call x.hi) x.lo) _ _ s
    · rintro _ _ ⟨i,x,g,⟨t,_⟩,rfl⟩ ⟨j,y,l,⟨r,_⟩,rfl⟩ e
      simp only [L,lo_cp,hi_cp] at e
      obtain ⟨q,h⟩ := U.distinct v (u.bound x t) (u.bound y r) g l e
      rw [h,u.inj _ _ t r q]
    rintro _ ⟨i,x,g,⟨t,q⟩,rfl⟩ X e
    simp only [L,lo_cp,hi_cp] at e
    exact z x t q X (U.at_rep v (u.bound _ t) g e).2
  apply cancel_factor U.pos
  exact ll (.inl (by grind only)) (ll (ll b U.cost) (.inl (by grind only)))

theorem evpow (t : N M) : pow (ev t) = pow t * pow t := by
  rw [←mul_eq,power_left]
  exact stretch_assoc 1 t t

theorem pair_price_count (v : 0 < n) (u : Strip d n a) (w : Strip d n b)
    (h : Matrix F) (p : ∀ x y, F x y ≤ 1)
    (s : Thin E₀ k) (z : ∀ x y, x < d → y < d → 0 < F x y → ∀ X,
      Directed.Product.part (fstTape X) n = a x → Directed.Product.part (sndTape X) n = b y → E₀ X) :
    pow k * totalMat d d F ≤ 4*(n*n) := by
  let U := Classical.choice (ticket_exists v)
  let A₀ := selectPair d F
  let A₁ := pile U.width (fun _ => A₀)
  have c : LocalPred M A₁ := fun t =>
    pileD (R:=fun _ => A₀) (fun _ i => pairDef h d i) (Num.const U.width) t
  have H := copies_card c (copies_card (pairDef h d) (pairCard h p d) U.width) U.width
  let L := fun t => join (U.rep (a (lo (hi (hi t)))) (lo t))
    (U.rep (b (hi (hi (hi t)))) (lo (hi t)))
  have g : pow k * (U.width * (U.width * totalMat d d F)) ≤ pow (ev U.depth) := by
    apply cover_count (t:=ev U.depth) (L:=L)
      (pileD (R:=fun _ => A₁) (fun _ i => c i) (Num.const _) ·) H
      (fun t => (U.repD ((FnV.fixed u.inside).call t.hi.hi.lo) t.lo).join
        (U.repD ((FnV.fixed w.inside).call t.hi.hi.hi) t.hi.lo)) _ _ s
    · rintro _ _ ⟨i,_,g,⟨j,_,l,⟨x,y,t,⟨r,_⟩,rfl⟩,rfl⟩,rfl⟩
        ⟨i',_,g',⟨j',_,l',⟨x',y',t',⟨r',_⟩,rfl⟩,rfl⟩,rfl⟩ e
      have f := parts e
      simp only [L,lo_cp,hi_cp,fst_join,snd_join] at f
      obtain ⟨q,h⟩ := U.distinct v (u.bound x t) (u.bound x' t') g g' f.1
      obtain ⟨q',h'⟩ := U.distinct v (w.bound y r) (w.bound y' r') l l' f.2
      rw [h,h',u.inj _ _ t t' q,w.inj _ _ r r' q']
    rintro _ ⟨i,_,g,⟨j,_,l,⟨x,y,t,⟨r,a⟩,rfl⟩,rfl⟩,rfl⟩ X e
    have f := parts e
    simp only [L,lo_cp,hi_cp,fst_join,snd_join] at f
    exact z x y t r a X (U.at_rep v (u.bound x t) g f.1).2 (U.at_rep v (w.bound y r) l f.2).2
  rw [evpow] at g
  have r := ll (mul_rle U.cost (pow U.depth)) (mul_lle _ U.cost)
  apply cancel_factor U.pos
  apply cancel_factor U.pos
  exact ll (.inl (by grind only)) (ll (ll g r) (.inl (by grind only)))

end Edge.Rigid

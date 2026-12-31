import Inverse.Generic
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

variable {D₀ : M.obj}

def hidden (B G Y : Real M) :=
  AE (fun R => ∀ V W, TLe V (join Y R) → TLe W (join Y R) →
    MartinLof (jump (jump V)) W → TLe (join B G) (join V W) →
      TLe G (join B (jump (jump V))))

def genericCut (Q Y C : Real M) :=
  TLe Q C ∧ TLe C Y ∧ ¬ TLe Y C ∧ ∃ B G,
    degree B = degree C ∧ degree (join B G) = degree Y ∧ OneGeneric B G

def KCut (Q Y C : Real M) :=
  TLe Q C ∧ TLe C Y ∧ ¬ TLe Y C ∧ ∃ B G,
    degree B = degree C ∧ degree (join B G) = degree Y ∧ OneGeneric B G ∧ hidden B G Y

theorem KCut.generic (h : KCut Q Y C) : genericCut Q Y C := by
  obtain ⟨l,u,s,b,g,p,r,d,_⟩ := h
  exact ⟨l,u,s,b,g,p,r,d⟩

theorem KCut.lower (h : KCut Q Y C) (v : TLe B Q) : KCut B Y C :=
  ⟨v.trans h.1,h.2⟩

theorem base_empty (h : genericCut Q Y C) : ¬ ∃ V, Base C Y V := by
  obtain ⟨_,_,_,b,g,p,r,d⟩ := h
  rintro ⟨V,l,z,m,e⟩
  have t := ((degree_eq _ _).mp p).1.trans l
  have w := (join_r _ _).trans ((degree_eq _ _).mp (e.trans r.symm)).1
  exact generic_no_random d w (random_down t m)

def glb (C E X : Real M) :=
  TLe X C ∧ TLe X E ∧ ∀ D, TLe D C → TLe D E → TLe D X

def Row (Q Y X : Real M) (D₀ : M.obj) :=
  KCut Q Y X ∧ (∀ i, KCut Q Y (entry M D₀ i)) ∧
  ∀ i j, i ≠ j → degree (join (entry M D₀ i) (entry M D₀ j)) = degree Y ∧
    glb (entry M D₀ i) (entry M D₀ j) X

theorem row_injective (h : Row Q Y X D₀) (e : i ≠ j) :
    degree (entry M D₀ i) ≠ degree (entry M D₀ j) := by
  intro p
  exact (h.2.1 i).2.2.1 (((degree_eq _ _).mp (h.2.2 i j e).1).2.trans
    (join_le (TLe.refl _) ((degree_eq _ _).mp p).2))

theorem row_further (h : Row Q Y X D₀) (i : N M) : degree X ≠ degree (entry M D₀ i) := by
  intro p
  have d := h.2.2 i (S i) (fun e => nlt (.inl e.symm) (next _))
  have a := ((degree_eq _ _).mp p).2.trans d.2.2.1
  exact (h.2.1 (S i)).2.2.1 (((degree_eq _ _).mp d.1).2.trans (join_le a (TLe.refl _)))

theorem same_row (h : Row Q Y X D₀) (i j : N M) :
    ¬ ∃ U V, Pair (entry M D₀ i) (entry M D₀ j) U V := by
  by_cases e : i = j
  · subst j
    exact undefined_comparable (TLe.refl _)
  rintro ⟨U,V,p⟩
  exact base_empty (h.2.1 i).generic ⟨U,p.1.1.chg (TLe.refl _) (h.2.2 i j e).1 rfl⟩

theorem genericD (a : RV A x) (b : RV A y) : D A (fun z => OneGeneric (x z) (y z)) := by
  let P := fun z (s : M.obj) => ∀ W : Real M,
    Computes (bit (x z)) (val M s) → Enumerates (val M s) W → ∀ j,
    OpenAt W j (y z) ∨ ∃ n, ∀ u, Agree (y z) u n → ¬OpenAt W j u
  apply D.congr (p:=fun z => ∀ s, P z s)
  · apply D.all
    apply D.allR
    let f := (FnV.rd (V.last A)).up
    let w := RV.view (V.last A.up)
    apply D.imp (D.comp a.up.up.bit f)
    apply D.imp (enumeratesD f w)
    apply D.allN
    let j := Num.norm (V.last A.up.up)
    apply (openD w.up j b.up.up.up).or
    apply D.exN
    apply allR
    let t := RV.view (V.last A.up.up.up.up)
    exact (agreeD b.up.up.up.up.up t (Num.norm (V.last _)).up).imp
      (openD w.up.up.up j.up.up t).neg
  intro z
  constructor
  · intro h g W c u
    obtain ⟨s,d⟩ := c.1
    have q := h s W
    rw [d.fun_eq] at q
    exact q c u
  exact fun h s W => h _ W

theorem hiddenD (a : RV A x) (b : RV A y) (c : RV A z) :
    D A (fun w => hidden (x w) (y w) (z w)) := by
  apply aeD
  apply allR
  apply allR
  let t := (c.up.up.up.join (RV.view (V.last A.up.up))).up.up
  let v := (RV.view (V.last A.up.up.up)).up
  let w := RV.view (V.last A.up.up.up.up)
  let l := a.up.up.up.up.up
  let u := b.up.up.up.up.up
  let k := jumpD (jumpD v)
  exact (D.TLe v t).imp ((D.TLe w t).imp ((mlD k w).imp
    ((D.TLe (l.join u) (v.join w)).imp (D.TLe u (l.join k)))))

theorem cutD (a : RV A x) (b : RV A y) (c : RV A z) :
    D A (fun w => KCut (x w) (y w) (z w)) := by
  apply (D.TLe a c).and
  apply (D.TLe c b).and
  apply (D.TLe b c).neg.and
  apply D.exR
  apply D.exR
  let r := (RV.view (V.last A)).up
  let t := RV.view (V.last A.up)
  exact ((V.degree r).eq (V.degree c.up.up)).and
    (((V.degree (r.join t)).eq (V.degree b.up.up)).and
    ((genericD r t).and (hiddenD r t b.up.up)))

end Inverse

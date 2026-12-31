import Directed.FiniteView
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000

variable {L R₀ : N M → Real M → Prop}

theorem eventually_thin (ad : AD M) (d : ChoiceDef M L)
    (t : ∀ j, Thin (L j) (S b₀)) :
    Thin (fun x => ∃ j, ∀ n, j ≤ n → L n x) b₀ := by
  let P := fun j x => ∀ n, j ≤ n → L n x
  have p : ChoiceDef M P := by
    intro Γ A _ _ i x
    apply IU823FO.D.allN
    let n := Num.norm (V.last A)
    exact (i.up.le n).imp (d n x.up)
  obtain ⟨W,C,e,r⟩ := open_rows ad p (S b₀)
  let Q := fun i x => OpenAt W 0 x ∨ OpenAt C i x
  have g : ChoiceDef M Q := fun i x =>
    (openR W 0 x).or (openD (RV.const C) i x)
  have a : nested Q := by
    intro i j v x u
    apply or_iff_not_imp_left.mpr
    intro w
    have y := (r x w i).mpr (u.resolve_left w)
    exact (r x w j).mp fun n l => y n (ll v l)
  have b (i) : Thin (Q i) b₀ := by
    apply (e.either (t i)).sub
    intro x h
    exact or_iff_not_imp_left.mpr fun u => (r x u i).mpr (h.resolve_left u) i (refl _)
  apply (union_price g a (fun i => (openO W 0).either (openO C i)) b).sub
  rintro x ⟨i,h⟩
  exact ⟨i,or_iff_not_imp_left.mpr fun v => (r x v i).mp h⟩

theorem measureD {P : Γ → Real M → Prop} (u : Num A p)
    (h : IU823FO.D A.up.up (fun w => P w.1.1 (view M w.2))) :
    Num A (fun w => size (P w) (p w)) := by
  apply countD (P:=fun w => IU821FO.slice (P w) (p w))
  apply IU823FO.D.exR
  exact ((Num.norm (V.last A)).up.eq (cylD (RV.view (V.last A.up)) u.up.up)).and h

def gather (L : N M → Real M → Prop) (n : N M) (x : Real M) :=
  ∃ i, i < n ∧ L i x

theorem gatherD (d : ChoiceDef M L) : ChoiceDef M (gather L) := by
  intro Γ A _ _ n x
  apply IU823FO.D.exN
  let i := Num.norm (V.last A)
  exact (i.lt n.up).and (d i x.up)

theorem gather_local (d : ∀ i, Local n (L i)) (m : N M) : Local n (gather L m) := by
  rintro x y h ⟨i,e,v⟩
  exact ⟨i,e,d i _ _ h v⟩

def Disjoint (L : N M → Real M → Prop) :=
  ∀ i j x, L i x → L j x → i = j

theorem gather_zero (L : N M → Real M → Prop) (n : N M) : size (gather L 0) n = 0 :=
  Card.value (Card.zero (by
    rintro _ ⟨_,_,i,e,_⟩
    exact lt0 i e))

theorem gather_step (d : ChoiceDef M L) (h : ∀ i, Local n (L i)) (r : Disjoint L)
    (m : N M) :
    size (gather L (S m)) n = plus (size (gather L m) n) (size (L m) n) := by
  apply size_add (fun x => gatherD d (Num.const m) x) (fun x => d (Num.const m) x)
    (gather_local h m)
  · rintro x ⟨i,v,l⟩ t
    exact ne_of_lt v (r i m x l t)
  intro x
  constructor
  · rintro ⟨i,c,z⟩
    rcases ltS.mp c with rfl|w
    · exact .inr z
    exact .inl ⟨i,w,z⟩
  rintro (⟨i,v,t⟩|t)
  · exact ⟨_,ltS.mpr (le_of_lt v),t⟩
  exact ⟨_,next _,t⟩

theorem gather_bound (d : ChoiceDef M L) (g : ChoiceDef M R₀)
    (h : ∀ i, Local n (L i)) (t : ∀ i, Local n (R₀ i))
    (u : Disjoint L) (v : Disjoint R₀)
    (a : ∀ i, stretch (size (L i) n) b₀ ≤ stretch (size (R₀ i) n) l) (m : N M) :
    stretch (size (gather L m) n) b₀ ≤ stretch (size (gather R₀ m) n) l := by
  apply IU823FO.D.ind (r:=fun m =>
    stretch (size (gather L m) n) b₀ ≤ stretch (size (gather R₀ m) n) l) _ _ _ m
  · let j := Num.norm (V.root M)
    have p {H : N M → Real M → Prop} (q : ChoiceDef M H) :
        Num (base M) (fun z => size (gather H (asN M z)) n) :=
      measureD (P:=fun z => gather H (asN M z)) (Num.const n)
        (gatherD q j.up.up (RV.view (V.last _)))
    exact (stretchD (p d) (Num.const _)).le (stretchD (p g) (Num.const _))
  · rw [gather_zero,gather_zero,zero_stretch,zero_stretch]
    exact refl _
  intro j f
  rw [gather_step d h u,gather_step g t v,stretch_add,stretch_add]
  exact sum_mono f (a j)

end Predictor

end Directed

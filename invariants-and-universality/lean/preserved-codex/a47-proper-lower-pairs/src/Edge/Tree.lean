import Directed.Laws
import InverseOrdinary
import CohenInternal.Tree
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {F H : Real M → Prop}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

/-- Backward induction through all levels of a model-finite binary tree. -/
theorem tree {L : N M → Real M → Prop}
    (r : ∀ {Γ : Type u} {A : Ctx M Γ} {p x}, Num A p → RV A x → D A (fun z => L (p z) (x z)))
    (endp : ∀ x, L n x)
    (step : ∀ i x, i < n → (∀ y, Agree x y i → L (S i) y) → L i x)
    (X : Real M) : L 0 X := by
  suffices ∀ j i x, plus i j = n → L i x from this n 0 X (by rw [comm,p0])
  intro j
  apply D.ind (r:=fun j => ∀ i x, plus i j = n → L i x) _ _ _ j
  · apply D.allN
    apply D.allR
    let a := (Num.norm (IU823FO.V.root M)).up.up
    let b := (Num.norm (IU823FO.V.last (base M))).up
    exact ((b.add a).eq (Num.const _)).imp (r b (RV.view (IU823FO.V.last (base M).up)))
  · intro i x h
    rw [p0] at h
    exact h.symm ▸ endp x
  intro j ih i x h
  rw [ps,← sp] at h
  exact step i x (Sle.mp (h ▸ leP (S i) j)) (fun y _ => ih _ y h)

def part (F : Real M → Prop) (X : Real M) (n : N M) (Y : Real M) := Agree X Y n ∧ F Y

theorem partR (h : Region M F) (X : Real M) (n : N M) : Region M (part F X n) :=
  fun a => (agreeD (RV.const _) a (Num.const _)).and (h a)

theorem partL (l : Local t F) (u : n ≤ t) (X : Real M) : Local t (part F X n) :=
  fun _ _ v a => ⟨fun i p => (a.1 i p).trans (v _ (tll p u)),l _ _ v a.2⟩

theorem partD (h : Region M F) (b : RV A x) (i : Num A p) (t : N M) :
    Num A (fun v => size (part F (x v) (p v)) t) := by
  apply countD (P:=fun v => slice (part F (x v) (p v)) t)
  apply D.exR
  let z := RV.view (IU823FO.V.last A.up)
  exact ((Num.norm (IU823FO.V.last A)).up.eq (cylD z (Num.const _))).and
    ((agreeD b.up.up z i.up.up).and (h z))

theorem part_zero (F : Real M → Prop) (X : Real M) : part F X 0 = F := by
  funext Y
  exact propext ⟨And.right,fun a => ⟨fun j h => (lt0 j h).elim,a⟩⟩

theorem part_split (h : Region M F) (l : Local t F) (u : n < t)
    (a : Agree B X n) (b : Agree B Y n) (g : bit X n = 0) (f : bit Y n = 1) :
    size (part F B n) t = plus (size (part F X (S n)) t) (size (part F Y (S n)) t) := by
  apply size_add (partR h _ _) (partR h _ _) (partL l (Sle.mpr u) _)
  · intro Z p q
    exact nz (f.symm.trans ((q.1 n (next _)).trans (((p.1 n (next _)).symm).trans g)))
  intro Z
  have child {W} (w : Agree B W n) (z : Agree B Z n) (r : bit W n = bit Z n) :
      Agree W Z (S n) := by
    intro j v
    rcases ltS.mp v with rfl|d
    · exact r
    exact (w _ d).symm.trans (z _ d)
  constructor
  · rintro ⟨p,q⟩
    rcases bit_cases Z n with e|e
    · exact .inl ⟨child a p (g.trans e.symm),q⟩
    exact .inr ⟨child b p (f.trans e.symm),q⟩
  rintro (⟨p,q⟩|⟨p,q⟩)
  · exact ⟨fun j d => (a _ d).trans (p j (trans d (next _))),q⟩
  exact ⟨fun j d => (b _ d).trans (p j (trans d (next _))),q⟩

theorem size_nil (v : ∀ X, ¬ F X) (t : N M) : size F t = 0 := by
  apply Card.value
  exact Card.zero fun _ ⟨X,_,x⟩ => v X x

end Edge

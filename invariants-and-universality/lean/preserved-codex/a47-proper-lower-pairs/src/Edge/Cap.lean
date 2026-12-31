import Edge.Tree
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

/-- The extra n ≤ t guard makes all finite counts effective even outside
the requested range. -/
def box (X : Real M) (n t : N M) (Y : Real M) := n ≤ t ∧ Agree X Y n

theorem boxL (X : Real M) (i t : N M) : Local t (box X i t) :=
  fun _ _ h p => ⟨p.1,fun _ l => (p.2 _ l).trans (h _ (tll l p.1))⟩

theorem boxR (X : Real M) (i t : N M) : Region M (box X i t) :=
  fun a => ((Num.const _).le (Num.const _)).and (agreeD (RV.const _) a (Num.const _))

theorem box_count {D : N M → Real M} (u : Digits B D) (v : Computes (bit B) a)
    (w : Computes (bit B) b) : Computes (bit B) (fun i => size (box (D i) (a i) (b i)) (b i)) := by
  apply sizePC (P:=fun i => box (D i) (a i) (b i)) w (fun _ => boxL _ _ _)
  exact (Check.le (v.ap ident.left) (w.ap ident.left)).both
    (agreePC (u.pre ident.left) (Digits.word ident.right) (v.ap ident.left))

def heavy (e : N M) (P : Real M) (k t : N M) (X : Real M) (n : N M) :=
  stretch (size (box X n t) t) k < size (trial e P X n t) t

theorem heavyD (e : N M) (P : Real M) (k t : N M) (b : RV A x) (i : Num A p) :
    D A (fun z => heavy e P k t (x z) (p z)) := by
  have d : Num A (fun z => size (box (x z) (p z) t) t) := by
    apply countD (P:=fun z => slice (box (x z) (p z) t) t)
    apply D.exR
    let y := RV.view (IU823FO.V.last A.up)
    exact ((Num.norm (IU823FO.V.last A)).up.eq (cylD y (Num.const _))).and
      ((i.up.up.le (Num.const _)).and (agreeD b.up.up y i.up.up))
  apply (stretchD d (Num.const _)).lt
  apply countD (P:=fun z => slice (trial e P (x z) (p z) t) t)
  apply D.exR
  let y := RV.view (IU823FO.V.last A.up)
  exact ((Num.norm (IU823FO.V.last A)).up.eq (cylD y (Num.const _))).and
    (LeastPredecessor.Internal.trialD (Num.const _) (RV.const _) b.up.up i.up.up (Num.const _) y)

theorem heavy_change (a : Agree X Y n) (g : heavy e P k t X n) : heavy e P k t Y n := by
  exact tll (llt (stretch_mono _ (size_mono (boxR _ _ _) (boxR _ _ _) t
    (fun _ h => ⟨h.1,fun _ r => (a _ r).trans (h.2 _ r)⟩))) g)
    (size_mono (trialR _ _ _ _ _) (trialR _ _ _ _ _) t (fun _ h => writes.change h a))

theorem heavy_grow (l : n ≤ t) (a : t ≤ s) (g : heavy e P k t X n) : heavy e P k s X n := by
  obtain ⟨j,rfl⟩ := apart a
  have b : box X n (plus t j) = box X n t := by
    funext y
    exact propext ⟨fun h => ⟨l,h.2⟩,fun h => ⟨ll l (leP _ _),h.2⟩⟩
  unfold heavy
  rw [b,size_scale (boxR _ _ _) (boxL _ _ _),stretch_swap]
  apply tll (stretch_lt j g)
  rw [← size_scale (trialR _ _ _ _ _) (trialL _ _ _ _ _)]
  exact size_mono (trialR _ _ _ _ _) (trialR _ _ _ _ _) _ (fun _ v => writes.grow v (leP _ _))

def cross (e : N M) (P : Real M) (k t : N M) (X : Real M) :=
  ∃ n, n < S t ∧ heavy e P k t X n

theorem cross_stages (e : N M) (P : Real M) : Stages P (cross e P) := by
  constructor
  · rintro k t X Y a ⟨n,l,h⟩
    exact ⟨n,l,heavy_change (a.mono (ltS.mp l)) h⟩
  · rintro k t s a X ⟨n,l,h⟩
    exact ⟨n,ltS.mpr (ll (ltS.mp l) a),heavy_grow (ltS.mp l) a h⟩
  unfold cross
  apply checkSome _ ident.right.left.succ
  exact Check.lt (shiftPC
    (box_count (Digits.word ident.left.right.right) ident.right ident.left.right.left)
    ident.left.left)
    (CohenInternal.trialCount e (Digits.fixed (TLe.refl _))
      (Digits.word ident.left.right.right) ident.right ident.left.right.left)

theorem crossR (e : N M) (P : Real M) (k t : N M) : Region M (cross e P k t) := by
  have a := cross_stages e P
  intro Γ C z r
  exact checked_region (a.localAt _ _) (a.check (kon k) (kon t) ident) r
end Edge

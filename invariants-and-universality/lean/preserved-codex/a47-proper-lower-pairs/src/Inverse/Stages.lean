import Inverse.Effective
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

variable {D₀ : N M → Real M} {h : Fn M}

def laterRate (i j : N M) := rate (S 1) (cp i (S j))

theorem chooseTimes (u : Computes (bit X) h) (d : Table D₀ h)
    (c : Computes (bit (jump X)) f) :
    ∃ a, Computes (bit (jump X)) a ∧ ∀ i j,
      j ≤ a (cp i j) ∧ ∃ v, Reaches (D₀ (cp i (f i))) 0 (laterRate i j) v (a (cp i j)) ∧
      Cap (D₀ (cp i (f i))) (laterRate i j) (S v) := by
  obtain ⟨l,g,t⟩ := selectDigits u d
  let r := fun i => cp (lo i) (f (lo i))
  let p := fun i : N M => laterRate (lo i) (hi i)
  have b : Computes (bit (jump X)) r := ident.left.pair (c.ap ident.left)
  have y := (ident (o:=bit (jump X))).left.pair ident.right.succ
  have v : Computes (bit (jump X)) p := ((kon (S 1)).add y.succ).add y.succ
  let H := fun i m => Reaches (D₀ (r i)) 0 (p i) (l (cp (r i) (p i))) m
  have s : Check (bit (jump X)) (fun z => H (lo z) (hi z)) := by
    have w := (Computes.trans (le_jump X) u).ap ((b.ap ident.left).pair ident.right)
    apply (Check.le (shiftPC ((g.ap (b.pair v)).ap ident.left) ident.right)
      (shiftPC w.right (v.ap ident.left))).congr
    intro z
    rw [(d _ _).2]
    rfl
  obtain ⟨a,va,ha⟩ := choose_check (P:=H) s (fun i => (t (r i) (p i)).1)
  refine ⟨_,ident.right.add va,fun i j => ?_⟩
  have q := ha (cp i j)
  simp only [H,r,p,lo_cp,hi_cp] at q
  simp only [hi_cp]
  exact ⟨leP _ _,_,reaches_later q (leQ _ _),(t _ _).2⟩

theorem cutTail (u : Reaches U 0 k i n) (b : Cap U k (S i)) (m : N M) :
    Local m (Tail U 0 n m) ∧ stretch (size (Tail U 0 n m) m) k ≤ pow m := by
  rcases total n m with l|l
  · exact ⟨tailL _ _ l,digit_tail u b l⟩
  have t : ∀ x, ¬ Tail U 0 n m x :=
    fun x v => v.2 (stage_mono (le_of_lt l) x v.1)
  have z : size (Tail U 0 n m) m = 0 :=
    (Card.zero (P:=slice (Tail U 0 n m) m) (fun _ ⟨x,_,p⟩ => t x p)).value
  refine ⟨fun x _ _ p => (t x p).elim,?_⟩
  rw [z,zero_stretch]
  exact zle _

def parcel (h f a : Fn M) (i : N M) :=
  let r := cp (lo i) (f (lo i))
  let before := if hi i = 0 then 0 else lo (h (cp r (a (cp (lo i) (pred (hi i))))))
  cp (a i) (cp (lo (h (cp r (a i)))) before)

theorem parcelPC (u : Computes o h) (b : Computes o f) (v : Computes o a) :
    Computes o (parcel h f a) := by
  have r := (ident (o:=o)).left.pair (b.ap ident.left)
  exact v.pair ((u.ap (r.pair v)).left.pair (ident.right.ifz (kon 0)
    (u.ap (r.pair (v.ap (ident.left.pair ident.right.prev)))).left))

theorem parcel_start (d : Table D₀ h) (a f : Fn M) (i : N M) :
    ExactMask (clip (parcel h f a (cp i 0))) (a (cp i 0))
      (stage (D₀ (cp i (f i))) 0 (a (cp i 0))) := by
  have p := clip_spec (parcel h f a (cp i 0))
  have w : ¬ ∃ x : Real M, Banned 0 x := fun ⟨_,z,u,_⟩ => empty_mask z u
  have e : IU8111.Diff (parcel h f a (cp i 0)) = stage (D₀ (cp i (f i))) 0 (a (cp i 0)) := by
    funext x
    apply propext
    simp only [IU8111.Diff,parcel,lo_cp,hi_cp,ite_true,(d _ _).1.bans (stageL _ _ _) x]
    exact ⟨And.left,fun u => ⟨u,fun t => w ⟨_,t⟩⟩⟩
  rwa [e,show lo (parcel h f a (cp i 0)) = a (cp i 0) from lo_cp _ _] at p

theorem parcel_more (d : Table D₀ h) (a f : Fn M) (i j : N M) :
    ExactMask (clip (parcel h f a (cp i (S j)))) (a (cp i (S j)))
      (Tail (D₀ (cp i (f i))) 0 (a (cp i j)) (a (cp i (S j)))) := by
  have p := clip_spec (parcel h f a (cp i (S j)))
  have e : IU8111.Diff (parcel h f a (cp i (S j))) =
      Tail (D₀ (cp i (f i))) 0 (a (cp i j)) (a (cp i (S j))) := by
    funext x
    apply propext
    simp only [IU8111.Diff,parcel,lo_cp,hi_cp,ite_eq_right (sn _),pred_s,Tail,(d _ _).1.bans (stageL _ _ _) x]
  rwa [e,show lo (parcel h f a (cp i (S j))) = a (cp i (S j)) from lo_cp _ _] at p

end Inverse

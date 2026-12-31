import Directed.Swap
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


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

namespace Letter
open PrimeRow
variable {u₀ p₀ q₀ h₀ a₀ b₀ c₀ d₀ : N M}

namespace Alt
variable {x₁ x₂ y₁ y₂ z₁ z₂ i₁ i₂ : N M}

def peel (z : N M) :=
  let n := IU823FO.pred (lo z)
  let u := splitAt (order n) (lo (hi z))
  cp n (cp (hi u) (send n (lo u) (hi (hi z))))

theorem peelPC : Effective (M:=M) peel :=
  fun o =>
    let a := @ident M o |>.left.prev
    let b := splitPC (orderPC a) ident.right.left
    let c := @ident M o |>.right.right
    a.pair (b.right.pair ((Check.eq b.left a).choose c
      (tauPC (kon 0) (kon 1) (tauPC a b.left c))))

def drive (z n : N M) := iter z (fun _ => peel) n

theorem drivePC (a₁ : Computes o a) (b₁ : Computes o b) :
    Computes o (fun i => drive (a i) (b i)) :=
  loop (s:=fun _ _ => peel) b₁ a₁ ((peelPC o).ap ident.right.right)

theorem driveD (h : Num A p) (w : Num A q) : Num A (fun x => drive (p x) (q x)) :=
  Num.iter (s:=fun _ _ => peel) h w ((FnV.fixed peelPC.inside).call (Num.norm (V.last _)))

theorem drive0 (z : N M) : drive z 0 = z :=
  iter_zero _ (s:=fun _ => peel) (fun _ a => (FnV.fixed peelPC.inside).call a)

theorem driveS (z n : N M) : drive z (S n) = peel (drive z n) :=
  iter_succ _ (s:=fun _ => peel) (fun _ a => (FnV.fixed peelPC.inside).call a) _

theorem driveFirst (z n : N M) : drive z (S n) = drive (peel z) n := by
  apply D.ind (r:=fun i => drive z (S i) = drive (peel z) i) _ _ _ n
  · let t := Num.norm (V.root M)
    exact (driveD (Num.const _) t.s).eq (driveD (Num.const _) t)
  · rw [driveS,drive0,drive0]
  intro i h
  rw [driveS,h,driveS]

def act (n x i : N M) :=
  hi (hi (drive (cp n (cp x i)) (IU823FO.pred (IU823FO.pred n))))

theorem actPC (h : Computes o a) (v : Computes o b) (w : Computes o c) :
    Computes o (fun i => act (a i) (b i) (c i)) :=
  (drivePC (h.pair (v.pair w)) h.prev.prev).right.right

theorem actD {r : Γ → N M} (h : Num A p) (v : Num A q) (w : Num A r) :
    Num A (fun z => act (p z) (q z) (r z)) :=
  (driveD (h.cp (v.cp w)) h.pred.pred).hi.hi

theorem act_two (x i : N M) : act (S 1) x i = i := by
  change act (S (S 0)) x i = i
  simp only [act,pred_s,drive0,hi_cp]

theorem act_step (h : 1 < n) (x i : N M) :
    act (S n) x i = act n (offset (order n) x) (send n (block (order n) x) i) := by
  have e : IU823FO.pred n = S (IU823FO.pred (IU823FO.pred n)) := by
    rcases casesN n with rfl|⟨k,rfl⟩
    · exact (lt0 _ h).elim
    rcases casesN k with rfl|⟨l,rfl⟩
    · exact (ir _ h).elim
    rw [pred_s,pred_s]
  rw [act,pred_s,e,driveFirst]
  simp only [peel,lo_cp,hi_cp,pred_s]
  rfl

theorem act_pack (v : 1 < n) (h : j < order n) (k i : N M) :
    act (S n) (pack (order n) k j) i = act n j (send n k i) := by
  rw [act_step v,(split_pack h k).1,(split_pack h k).2]

theorem smaller (h : 1 < n) (p : i < order (S n)) :
    block (order n) i ≤ n ∧ offset (order n) i < order n := by
  rw [order_step h] at p
  obtain ⟨l,u⟩ := unpack_bound (order_pos h) p
  exact ⟨ltS.mp l,u⟩

theorem extends_letter (h : 1 < n) (p : i < order n) (v : k ≤ n) :
    pack (order n) k i < order (S n) := by
  rw [order_step h]
  exact packed (ltS.mpr v) p

end Alt
end Letter

end Product

end Directed

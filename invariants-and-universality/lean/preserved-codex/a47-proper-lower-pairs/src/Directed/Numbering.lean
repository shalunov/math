import Directed.Threshold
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

variable {g : Arithmetic M} {D₀ : Design M}

variable {L : Real M → Fn M} {T₀ : Fn M → Fn M}

variable {h₀ p₀ a₀ b₀ c₀ : N M}

def volume (g : Arithmetic M) := iter 1 (fun i y => times y (g.size i))

theorem vol_step (g : Arithmetic M) : Step (fun i y => times y (g.size i)) :=
  fun a b => timesD b ((FnV.fixed g.sizePC.inside).call a)

theorem volumeD (g : Arithmetic M) (a : Num A p) : Num A (fun z => volume g (p z)) :=
  Num.iter (s:=fun _ i y => times y (g.size i)) (Num.const 1) a
    (vol_step g (Num.norm (V.last _)).up (Num.norm (V.last _)))

theorem volume_zero (g : Arithmetic M) : volume g 0 = 1 := iter_zero 1 (vol_step g)
theorem volume_step (g : Arithmetic M) (n) : volume g (S n) = times (volume g n) (g.size n) :=
  iter_succ _ (vol_step g) _

theorem volume_pos (g : Arithmetic M) (n) : 0 < volume g n := by
  apply D.ind (r:=fun n => 0 < volume g n) _ _ _ n
  · exact (Num.const _).lt (volumeD g (Num.norm (V.root M)))
  · rw [volume_zero];exact next _
  intro k p
  rw [volume_step]
  exact tll p (grow (g.pos _) _)

def numeral (g : Arithmetic M) (x : Fn M) :=
  iter 0 (fun i y => plus (times y (g.size i)) (x i))

theorem num_step (g : Arithmetic M) (a : Inside x₀) :
    Step (fun i y => plus (times y (g.size i)) (x₀ i)) :=
  fun i y => (vol_step g i y).add ((FnV.fixed a).call i)

theorem numeralD {f : Γ → Fn M} (g : Arithmetic M) (d : FnV A f) (a : Num A p) :
    Num A (fun z => numeral g (f z) (p z)) :=
  Num.iter (s:=fun z i y => plus (times y (g.size i)) (f z i)) (Num.const 0) a
    ((vol_step g (Num.norm (V.last _)).up (Num.norm (V.last _))).add (Num.up d))

theorem numeral_zero (g : Arithmetic M) (a : Inside x₀) : numeral g x₀ 0 = 0 :=
  iter_zero _ (num_step g a)

theorem numeral_step (g : Arithmetic M) (a : Inside x₀) (n) :
    numeral g x₀ (S n) = plus (times (numeral g x₀ n) (g.size n)) (x₀ n) :=
  iter_succ _ (num_step g a) _

theorem numeral_same (g : Arithmetic M) (a : Inside x₀) (b : Inside y₀)
    (p : SamePrefix n x₀ y₀) : numeral g x₀ n = numeral g y₀ n := by
  apply D.ind (r:=fun i => SamePrefix i x₀ y₀ → numeral g x₀ i = numeral g y₀ i) _ _ _ n p
  · let k := Num.norm (V.root M)
    exact (sameD a b k).imp ((numeralD g (FnV.fixed a) k).eq (numeralD g (FnV.fixed b) k))
  · intro _;rw [numeral_zero g a,numeral_zero g b]
  intro i ih t
  rw [numeral_step g a,numeral_step g b,ih (shorter t (.inr (next _))),t _ (next _)]

def ValidTo (g : Arithmetic M) (n : N M) (x : Fn M) := ∀ i, i < n → x i < g.size i

theorem validToD (g : Arithmetic M) (a : Inside x₀) (t : Num A p) :
    D A (fun z => ValidTo g (p z) x₀) := by
  apply D.allN
  let i := Num.norm (V.last A)
  exact (i.lt t.up).imp (((FnV.fixed a).call i).lt ((FnV.fixed g.sizePC.inside).call i))

theorem numeral_range (a : Inside x₀) (p : ValidTo g n x₀) :
    numeral g x₀ n < volume g n := by
  apply D.ind (r:=fun i => ValidTo g i x₀ → numeral g x₀ i < volume g i) _ _ _ n p
  · let k := Num.norm (V.root M)
    exact (validToD g a k).imp ((numeralD g (FnV.fixed a) k).lt (volumeD g k))
  · intro _;rw [numeral_zero g a,volume_zero];exact next _
  intro i ih h
  have e := Grid.scaled_mono (Sle.mpr (ih (fun j l => h j (trans l (next _))))) (g.size i)
  rw [timesS] at e
  rw [numeral_step g a,volume_step]
  exact tll (strictR _ (h i (next _))) e

theorem digit_inj {x y : N M} (l : x < k) (m : y < k)
    (t : plus (times i k) x = plus (times j k) y) : i = j ∧ x = y := by
  have u (p q z v : N M) (a : p < q) (b : z < k)
      (c : plus (times p k) z = plus (times q k) v) : False := by
    have e := Grid.scaled_mono (Sle.mpr a) k
    rw [timesS] at e
    exact nlt (ll (ll e (leP _ _)) (.inl c.symm)) (strictR _ b)
  have e := anti ((total _ _).resolve_right fun a => u _ _ _ _ a m t.symm)
    ((total _ _).resolve_right fun a => u _ _ _ _ a l t)
  exact ⟨e,cancel (by rw [←e] at t;exact t)⟩

theorem numeral_inj (a : Inside x₀) (b : Inside y₀) (p : ValidTo g n x₀) (q : ValidTo g n y₀)
    (e : numeral g x₀ n = numeral g y₀ n) : SamePrefix n x₀ y₀ := by
  apply D.ind (r:=fun i => ValidTo g i x₀ → ValidTo g i y₀ →
    numeral g x₀ i = numeral g y₀ i → SamePrefix i x₀ y₀) _ _ _ n p q e
  · let k := Num.norm (V.root M)
    exact (validToD g a k).imp ((validToD g b k).imp
      (((numeralD g (FnV.fixed a) k).eq (numeralD g (FnV.fixed b) k)).imp (sameD a b k)))
  · exact fun _ _ _ _ t => (lt0 _ t).elim
  intro i ih h v t
  rw [numeral_step g a,numeral_step g b] at t
  obtain ⟨w,u⟩ := digit_inj (h i (next _)) (v i (next _)) t
  exact next_same (ih (fun j l => h j (trans l (next _))) (fun j l => v j (trans l (next _))) w) u

end Product

end Directed

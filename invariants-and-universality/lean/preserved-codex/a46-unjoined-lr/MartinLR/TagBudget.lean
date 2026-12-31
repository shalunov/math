import MartinLR.Blocks
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K : Real M} {i j k l n m d w v : N M}

namespace Blocks
open Listing.Lottery
variable {H : N M → Prop} {P : N M → Real M → Prop}

def Any (P : N M → Real M → Prop) (b : N M) (x : Real M) :=
  ∃ i, i < b ∧ P i x

theorem anyD (p : ChoiceDef M P) : ChoiceDef M (Any P) := by
  intro Γ C i x a b
  apply D.exN
  let j := Num.norm (IU823FO.V.last C)
  exact (j.lt a.up).and (p j b.up)

theorem anyS (P : N M → Real M → Prop) (j : N M) (x : Real M) :
    Any P (S j) x ↔ Any P j x ∨ P j x := by
  constructor
  · rintro ⟨i,e,g⟩
    rcases ltS.mp e with rfl|h
    · exact .inr g
    exact .inl ⟨_,h,g⟩
  exact fun h => h.elim (fun ⟨i,l,g⟩ => ⟨i,ltS.mpr (.inr l),g⟩) (fun g => ⟨_,next _,g⟩)

theorem anyR (p : ChoiceDef M P) (n : N M) : Region M (Any P n) :=
  fun x => anyD p (Num.const _) x

theorem anyNum (p : ChoiceDef M P) {v : Γ → N M} (a : Num C v) (n : N M) :
    Num C (fun z => size (Any P (v z)) n) := by
  apply countD (P:=fun z => slice (Any P (v z)) n)
  apply D.exR
  let r := RV.view (IU823FO.V.last C.up)
  exact ((Num.norm (IU823FO.V.last C)).up.eq (cylD r (Num.const _))).and (anyD p a.up.up r)

theorem anyZero (P : N M → Real M → Prop) (n : N M) : size (Any P 0) n = 0 :=
  size_none (fun _ ⟨i,l,_⟩ => lt0 i l) _

theorem anySub (p : ChoiceDef M P) (i n : N M) :
    size (Any P (S i)) n ≤ plus (size (Any P i) n) (size (P i) n) :=
  size_union (anyR p _) (fun x => p (Num.const _) x) (anyR p _)
    (fun x => (anyS _ i x).mp) n

def rate (H : N M → Prop) (n i : N M) :=
  if H i then pow (cut n (lo i)) else 0

/-- Sum of 2^(-lo i) for true tags below m, in units of 2^(-n) when m ≤ n. -/
def price (H : N M → Prop) (m n : N M) := sigma m (rate H n)

theorem rateIn (h : LocalPred M H) (n : N M) : Inside (rate H n) :=
  let q := Num.norm (IU823FO.V.root M)
  graph_exists (Num.cond (h q) (stretchD (Num.const _) ((Num.const n).cut q.lo)) (Num.const _))

theorem priceD (h : LocalPred M H) {v : Γ → N M} (q : Num C v) (n : N M) :
    Num C (fun z => price H (v z) n) := sigmaD q (FnV.fixed (rateIn h n))

theorem priceS (h : LocalPred M H) (i n : N M) :
    price H (S i) n = plus (price H i n) (rate H n i) :=
  sigmaS (rateIn h _) _

theorem price0 (h : LocalPred M H) (n : N M) : price H 0 n = 0 := sigma0 (rateIn h n)

theorem charge_price (p : ChoiceDef M P) (h : LocalPred M H)
    (c : ∀ i, i < m → stretch (size (P i) n) j ≤ stretch (rate H n i) k) :
    stretch (size (Any P m) n) j ≤ stretch (price H m n) k := by
  apply D.ind (r:=fun i => i ≤ m → stretch (size (Any P i) n) j ≤ stretch (price H i n) k)
    _ _ _ m (refl _)
  · let t := Num.norm (IU823FO.V.root M)
    exact (t.le (Num.const _)).imp ((stretchD (anyNum p t _) (Num.const _)).le
      (stretchD (priceD h t _) (Num.const _)))
  · intro _
    rw [anyZero,price0 h,zero_stretch,zero_stretch];exact refl _
  intro i g l
  apply ll (stretch_mono _ (anySub p _ _))
  rw [priceS h,stretch_add,stretch_add]
  exact sum_mono (g (.inr (Sle.mp l))) (c i (Sle.mp l))

def blocks (H : N M → Prop) (i : N M) (x : Real M) := H i ∧ ZeroBlock i x

theorem blocksD (h : LocalPred M H) : ChoiceDef M (blocks H) :=
  fun a x => (h a).and (blockD a x)

theorem older (H : N M → Prop) (i : N M) : Local (tri i) (Any (blocks H) i) := by
  rintro _ _ a ⟨b,t,p,z⟩
  exact ⟨_,t,p,blockL _ _ _ (a.mono (ll (fits _) (monoT (Sle.mpr t)))) z⟩

theorem independent_bound (h : LocalPred M H) (u : Positive U d)
    (e : ∀ i, H i → ∀ x, ZeroBlock i x → OpenAt U 0 x)
    (q : tri (S i) ≤ n) :
    pow (cut n (lo i)) ≤ stretch (size
      (fun x => ¬Any (blocks H) i x ∧ ZeroBlock i x) n) d := by
  let P := fun x => ¬Any (blocks H) i x
  have t : Region M P := fun x => (anyR (blocksD h) i x).neg
  have l : Local (tri i) P := (older H i).neg
  have g := lower t l (fun x z ⟨a,_,b,c⟩ => z (e a b x c)) u
  have v : Local (plus (tri i) (lo i)) (fun x => P x ∧ ZeroBlock i x) :=
    fun _ _ a r => ⟨l _ _ (a.mono (leP _ _)) r.1,blockL _ _ _ a r.2⟩
  have r : Region M (fun x => P x ∧ ZeroBlock i x) := fun x => (t x).and (blockD (Num.const _) x)
  obtain ⟨k,rfl⟩ := apart (ll (fits i) q)
  rw [size_scale r v,independent t l,stretch_swap _ k d,
    comm (tri i) (lo i),add_assoc,Exit.cut_plus,pow_add]
  exact stretch_mono _ g

theorem price_bound_long (h : LocalPred M H) (u : Positive U d)
    (e : ∀ i, H i → ∀ x, ZeroBlock i x → OpenAt U 0 x) (q : tri m ≤ n) :
    price H m n ≤ stretch (pow n) d := by
  have z : price H m n ≤ stretch (size (Any (blocks H) m) n) d := by
    apply D.ind (r:=fun i => tri i ≤ n →
      price H i n ≤ stretch (size (Any (blocks H) i) n) d) _ _ _ m q
    · let t := Num.norm (IU823FO.V.root M)
      exact (t.tri.le (Num.const _)).imp ((priceD h t _).le
        (stretchD (anyNum (blocksD h) t _) (Num.const _)))
    · intro _; rw [price0 h];exact zle _
    intro i ih v
    have y := ll (monoT (.inr (next i))) v
    rw [priceS h,rate]
    by_cases b : H i
    · let T := Any (blocks H) i
      have l : Region M T := anyR (blocksD h) i
      have a : size (Any (blocks H) (S i)) n =
          plus (size T n) (size (fun x => ¬T x ∧ ZeroBlock i x) n) := by
        apply size_add l (fun x => (l x).neg.and (blockD (Num.const _) x)) ((older H i).upward y)
        · exact fun _ a g => g.1 a
        intro x
        rw [anyS]
        exact ⟨fun w => (em (T x)).imp id fun r =>
          ⟨r,(w.resolve_left r).2⟩,fun w => w.imp id fun r => ⟨b,r.2⟩⟩
      rw [a,stretch_add,ite_eq_left b]
      exact sum_mono (ih y) (independent_bound h u e v)
    rw [ite_eq_right b,p0]
    exact ll (ih y) (stretch_mono _ (size_mono (anyR (blocksD h) i)
      (anyR (blocksD h) _) _ (fun _ p => (anyS _ _ _).mpr (.inl p))))
  exact ll z (stretch_mono _ (size_le (anyR (blocksD h) m) n))

theorem price_scale (h : LocalPred M H) (q : m ≤ n) (k : N M) :
    price H m (plus n k) = stretch (price H m n) k := by
  apply D.ind (r:=fun i => i ≤ n → price H i (plus n k) = stretch (price H i n) k)
    _ _ _ m q
  · let t := Num.norm (IU823FO.V.root M)
    exact (t.le (Num.const _)).imp ((priceD h t _).eq (stretchD (priceD h t _) (Num.const _)))
  · intro _;rw [price0 h,price0 h,zero_stretch]
  intro i ih l
  rw [priceS h,priceS h,ih (.inr (Sle.mp l)),stretch_add]
  unfold rate
  split
  · obtain ⟨b,rfl⟩ := apart (ll (lo_le i) (.inr (Sle.mp l)))
    rw [add_assoc,Exit.cut_plus,Exit.cut_plus,pow_add]
  rw [zero_stretch]

theorem price_bound (h : LocalPred M H) (u : Positive U d)
    (e : ∀ i, H i → ∀ x, ZeroBlock i x → OpenAt U 0 x) (q : m ≤ n) :
    price H m n ≤ stretch (pow n) d := by
  have t := price_bound_long h u e (m:=m) (leQ n (tri m))
  rw [price_scale h q,pow_add,stretch_swap _ _ d] at t
  exact cancel_stretch t

end Blocks
end MartinLR

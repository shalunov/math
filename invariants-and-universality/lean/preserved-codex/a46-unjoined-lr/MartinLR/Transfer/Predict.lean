import FirstJump.Transfer.Internal
import RR.ModelUniformTail
import YuCylinder

/-! Adaptive prediction at a fixed input. A pair of reals decides on each
strict tape prefix whether to bet and which sign to predict. The time of
a bet may depend on every preceding bit. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

namespace Prediction

variable {p q a x y : Real M} {m n t k : N M}
variable {P Q X Y : Γ → Real M} {T U W : Γ → N M}

def act (p : Real M) (x : Real M) (i : N M) := bit p (Cyl x i)
def bets (p x : Real M) (i : N M) := sigma i (act p x)
def Perfect (p q : Real M) (t m n : N M) (x : Real M) :=
  ∃ k, t ≤ k ∧ k ≤ n ∧ plus (bets p x t) m ≤ bets p x k ∧
    ∀ i, t ≤ i → i < k → act p x i = 1 → bit x i = act q x i
def Branch (p q : Real M) (a : Real M) (t m n : N M) (x : Real M) :=
  Agree a x t ∧ Perfect p q t m n x

theorem actD (p : RV A P) (x : RV A X) (i : Num A T) :
    Num A (fun z => act (P z) (X z) (T z)) := bitD p (cylD x i)
theorem actIn (p x : Real M) : Inside (act p x) :=
  graph_exists (actD (RV.const _) (RV.const _) (Num.norm (V.root M)))
theorem betsD (p : RV A P) (x : RV A X) (i : Num A T) :
    Num A (fun z => bets (P z) (X z) (T z)) :=
  sigmaD (F:=fun z => act (P z) (X z)) i (actD p.up x.up (Num.norm (V.last A)))
theorem perfectD (p : RV A P) (q : RV A Q) (t : Num A T) (m : Num A U) (n : Num A W)
    (x : RV A X) : D A (fun z => Perfect (P z) (Q z) (T z) (U z) (W z) (X z)) := by
  apply D.exN
  let k := Num.norm (V.last A)
  apply (t.up.le k).and
  apply (k.le n.up).and
  apply (((betsD p x t).add m).up.le (betsD p.up x.up k)).and
  apply D.allN
  let i := Num.norm (V.last A.up)
  exact (t.up.up.le i).imp ((i.lt k.up).imp
    (((actD p.up.up x.up.up i).eq (Num.const _)).imp
      ((bitD x.up.up i).eq (actD q.up.up x.up.up i))))

theorem act_eq (p : Real M) (h : Agree x y t) : act p x t = act p y t :=
  congrArg (bit p) (cyl_eq h)
theorem bets_eq (p : Real M) (h : Agree x y t) : bets p x t = bets p y t :=
  sigma_eq (actIn _ _) (actIn _ _) fun _ e => act_eq _ (h.mono (le_of_lt e))
theorem perfectL (p q : Real M) (l : t ≤ n) (m : N M) :
    Local n (Perfect p q t m n) := by
  rintro x y h ⟨k,d,e,g,v⟩
  rw [bets_eq p (h.mono l),bets_eq p (h.mono e)] at g
  refine ⟨k,d,e,g,fun i r a u => ?_⟩
  have b := tll a e
  rw [← h i b,← act_eq q (h.mono (le_of_lt b))]
  exact v i r a ((act_eq p (h.mono (le_of_lt b))).trans u)

theorem branchR (p q a : Real M) (t m n : N M) :
    Region M (Branch p q a t m n) :=
  fun x => (agreeD (RV.const _) x (Num.const _)).and
    (perfectD (RV.const _) (RV.const _) (Num.const _) (Num.const _) (Num.const _) x)

theorem volumeD (p q : Real M) (a : RV A X) (t : Num A T) (m : Num A U) (n : Num A W) :
    Num A (fun z => size (Branch p q (X z) (T z) (U z) (W z)) (W z)) := by
  apply countD (P:=fun z => slice (Branch p q (X z) (T z) (U z) (W z)) (W z))
  apply D.exR
  let w := (Num.norm (V.last A)).up
  let b := RV.view (V.last A.up)
  exact (w.eq (cylD b n.up.up)).and ((agreeD a.up.up b t.up.up).and
    (perfectD (RV.const _) (RV.const _) t.up.up m.up.up n.up.up b))

theorem cylinder (p q a : Real M) (t m n : N M) :
    size (Branch p q a t m (plus t n)) (plus t n) ≤ pow n := by
  let E := fun y => Agree a y t
  have d : Region M E := fun r => agreeD (RV.const a) r (Num.const t)
  have l : Local t E := fun _ _ u v i j => (v i j).trans (u i j)
  have c : size E t = 1 := by
    apply Card.value
    apply Card.one (a:=Cyl a t)
    intro w
    exact ⟨fun ⟨_,v,h⟩ => v.trans (cyl_eq h).symm,fun z => ⟨a,z,fun _ _ => rfl⟩⟩
  apply ll (size_mono (branchR _ _ _ _ _ _) d _ (fun _ h => h.1))
  rw [size_scale d l,c]
  exact refl _

theorem two (x : Real M) (i : N M) : bit x i = 0 ∨ bit x i = 1 := by
  unfold bit; split <;> simp

theorem follow (v : Agree a y t) (w : Agree a x t) (b : bit y t = bit x t) :
    Agree y x (S t) := by
  intro i l
  rcases ltS.mp l with rfl|h
  · exact b
  exact (v i h).symm.trans (w i h)

theorem step (g : Perfect p q t (S m) n x) :
    bit x t = act q x t ∨ act p x t = 0 := by
  obtain ⟨k,d,_,b,v⟩ := g
  rcases d with rfl|d
  · rw [ps] at b
    exact (nlt b (ltS.mpr (leP _ _))).elim
  rcases two p (Cyl x t) with h|h
  · exact .inr h
  exact .inl (v t (refl _) d h)

theorem shift (g : Perfect p q t (S m) n x) :
    Perfect p q (S t) (if act p x t = 1 then m else S m) n x := by
  obtain ⟨k,d,e,b,v⟩ := g
  rcases d with rfl|d
  · rw [ps] at b
    exact (nlt b (ltS.mpr (leP _ _))).elim
  refine ⟨k,Sle.mpr d,e,?_,fun i l => v i (ll (le_of_lt (next _)) l)⟩
  unfold bets at *
  rw [sigmaS (actIn p x)]
  have a : act p x t = 0 ∨ act p x t = 1 := two _ _
  rcases a with a|a
  · rw [a,ite_eq_right (Ne.symm nz),p0]; exact b
  rw [a,ite_eq_left rfl,plus_one,sp,←ps]; exact b

/-- At an arbitrary history of length t, charge the successes on its
extensions. Each actual prediction removes one of the two children. -/
theorem volume (p q : Real M) (n t m : N M) (a : Real M) :
    stretch (size (Branch p q a t m (plus t n)) (plus t n)) m ≤ pow n := by
  revert t m a
  apply D.ind (r:=fun n => ∀ t m a,
    stretch (size (Branch p q a t m (plus t n)) (plus t n)) m ≤ pow n) _ _ _ n
  · apply D.allN
    apply D.allN
    apply allR
    let j := (Num.norm (V.root M)).up.up.up
    let t := (Num.norm (V.last (base M))).up.up
    let m := (Num.norm (V.last (base M).up)).up
    let a := RV.view (V.last (base M).up.up)
    exact (stretchD (volumeD p q a t m (t.add j)) m).le (stretchD (Num.const _) j)
  · intro t m a
    rcases casesN m with rfl|⟨m,rfl⟩
    · rw [stretch_zero]; exact cylinder _ _ _ _ _ _
    have z : size (Branch p q a t (S m) (plus t 0)) (plus t 0) = 0 := by
      apply Card.value; apply Card.zero
      rintro _ ⟨x,_,_,k,u,b,v,_⟩
      rw [p0] at b
      rw [anti b u,ps] at v
      exact nlt v (ltS.mpr (leP _ _))
    rw [z,zero_stretch]; exact zle _
  intro n ih t m a
  rcases casesN m with rfl|⟨m,rfl⟩
  · rw [stretch_zero]; exact cylinder _ _ _ _ _ _
  rw [ps,←sp,pow,stretch_s 1]
  let w := plus (S t) n
  rcases two p (Cyl a t) with b|b
  · obtain ⟨r,f,h⟩ := Exit.bit_split a t 0 (.inl rfl)
    obtain ⟨s,g,j⟩ := Exit.bit_split a t 1 (.inr rfl)
    have sub : size (Branch p q a t (S m) w) w ≤ plus
        (size (Branch p q r (S t) (S m) w) w) (size (Branch p q s (S t) (S m) w) w) := by
      apply union_count (size_card (branchR _ _ _ _ _ _) _)
        (size_card (branchR _ _ _ _ _ _) _) (size_card (branchR _ _ _ _ _ _) _)
        (slice_local (branchR _ _ _ _ _ _) _) (slice_local (branchR _ _ _ _ _ _) _)
      rintro _ ⟨x,rfl,u,v⟩
      have l := shift v
      have y : act p x t = 0 := (act_eq p u).symm.trans b
      rw [y,ite_eq_right (Ne.symm nz)] at l
      rcases two x t with e|e
      · exact .inl ⟨x,rfl,follow f u (h.trans e.symm),l⟩
      exact .inr ⟨x,rfl,follow g u (j.trans e.symm),l⟩
    apply ll (stretch_mono _ sub)
    rw [stretch_add]
    exact sum_mono (ih _ _ r) (ih _ _ s)
  obtain ⟨r,f,h⟩ := Exit.bit_split a t (act q a t) (two _ _)
  have sub : size (Branch p q a t (S m) w) w ≤ size (Branch p q r (S t) m w) w := by
    apply size_mono (branchR _ _ _ _ _ _) (branchR _ _ _ _ _ _)
    rintro x ⟨u,v⟩
    have y : act p x t = 1 := (act_eq p u).symm.trans b
    have e := (step v).resolve_right (fun d => nz (y.symm.trans d))
    have l := shift v
    rw [y,ite_eq_left rfl] at l
    exact ⟨follow f u ((h.trans (act_eq q u)).trans e.symm),l⟩
  apply ll (stretch_mono _ sub)
  rw [stretch_s]
  exact sum_mono (ih _ _ r) (ih _ _ r)

def Win (p q : Real M) (m : N M) (x : Real M) := ∃ n, Perfect p q 0 m n x

theorem winD (p : RV A P) (q : RV A Q) (m : Num A U) (x : RV A X) :
    D A (fun z => Win (P z) (Q z) (U z) (X z)) := by
  apply D.exN
  exact perfectD p.up q.up (Num.const _) m.up (Num.norm (V.last A)) x.up

/-- Section 7, including arbitrary tape-dependent waiting times. -/
theorem win_thin (p q : Real M) (m : N M) : Thin (Win p q m) m := by
  apply union_price (P:=Perfect p q 0 m)
    (fun n x => perfectD (RV.const _) (RV.const _) (Num.const _) (Num.const _) n x)
    _ (fun n => (perfectL p q (zle n) m).overt)
  · intro n
    have e : Perfect p q 0 m n = Branch p q p 0 m n := by
      funext x; exact propext ⟨fun g => ⟨fun _ d => (lt0 _ d).elim,g⟩,And.right⟩
    apply RR.Internal.Reading.clopen_thin
      (fun x => perfectD (RV.const _) (RV.const _) (Num.const _) (Num.const _) (Num.const _) x)
      (perfectL p q (zle n) m)
    rw [e]; simpa only [zp] using volume p q n 0 m p
  rintro _ _ l x ⟨k,d,f,u⟩
  exact ⟨k,d,ll f l,u⟩

end Prediction
end MartinLR.Transfer


import IU823Nums
open ZFSet (pair)
open IU1082 (nat)
noncomputable section
namespace IU823
universe u v w
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β}
variable {n m : α → ℕ}

set_option maxHeartbeats 800000
theorem D.each {p : α × β → Prop} (B : Box Z β)
    (h : D (A.prod B) p) : D A (fun a => ∀ b, p (a,b)) :=
  D.all (r:=fun x y => p (x,y)) B h

theorem D.some {p : α × β → Prop} (B : Box Z β)
    (h : D (A.prod B) p) : D A (fun a => ∃ b, p (a,b)) :=
  D.ex (r:=fun x y => p (x,y)) B h

theorem V.iter (B : Box Z β) (inj : Function.Injective B.c)
    {b : α → β} {s : α → ℕ → β → β} (hn : Num A n)
    (hb : V A (fun x => B.c (b x)))
    (hs : V ((A.prod (N Z)).prod B) (fun p => B.c (s p.1.1 p.1.2 p.2))) :
    V A (fun x => B.c (Nat.rec (motive:=fun _ => β) (b x) (s x) (n x))) := by
  let G := ((N Z).prod B).sub
  let C := A.prod B
  let E := C.prod G
  let F := E.prod (N Z)
  let H := F.prod B
  have h0 := ((V.const (Z.natural 0)).pairing ((hb.up B).up G)).mem (V.snd C G)
  have mi := Num.last E
  have i := mi.up B
  have ml := (mi.lt (((hn.up B).up G).up (N Z))).up B
  have gy := ((V.snd C G).up (N Z)).up B
  have v := V.snd F B
  have ha := (((V.fst A B).up G).up (N Z)).up B
  have hnext := hs.comp (B:=H) (r:=fun p => ((p.1.1.1.1,p.1.2),p.2))
    ((ha.pairing i.v).pairing v)
  have hh := D.each (N Z) (D.each B (ml.imp (((i.v.pairing v).mem gy).imp
    ((i.succ.v.pairing hnext).mem gy))))
  have he := D.each B ((((((hn.up B).up G).up B).v.pairing (V.snd E B)).mem
      ((V.snd C G).up B)).imp ((V.snd E B).eq (((V.snd A B).up G).up B)))
  apply V.of_def (r:=fun x => Nat.rec (motive:=fun _ => β) (b x) (s x) (n x)) B
  apply (D.some G (h0.and (hh.and he))).congr
  intro x
  refine Iff.trans ?_ (trace_iff B inj (b x.1) (s x.1) (n x.1) x.2)
  apply exists_congr
  intro t
  apply and_congr Iff.rfl
  apply and_congr _ Iff.rfl
  exact forall_congr' fun i => ⟨fun e l y => e y l,fun e y l => e l y⟩

theorem Num.iter {b : α → ℕ} {s : α → ℕ → ℕ → ℕ} (hn : Num A n)
    (hb : Num A b)
    (hs : Num ((A.prod (N Z)).prod (N Z)) (fun p => s p.1.1 p.1.2 p.2)) :
    Num A (fun x => Nat.rec (motive:=fun _ => ℕ) (b x) (s x) (n x)) :=
  V.iter (b:=b) (s:=s) (N Z) IU1082.nat_injective hn hb hs

theorem Num.congr (h : Num A n) (e : ∀ a, n a = m a) : Num A m := funext e ▸ h

theorem Num.add (hn : Num A n) (hm : Num A m) : Num A (fun x => n x + m x) :=
  (Num.iter (s:=fun _ _ y => y+1) hm hn (Num.last _).succ).congr (by
    intro x; induction m x with
    | zero => rfl
    | succ j ih => exact congrArg Nat.succ ih)

theorem Num.mul (hn : Num A n) (hm : Num A m) : Num A (fun x => n x * m x) :=
  (Num.iter (s:=fun x _ y => y+n x) hm (Num.const 0)
    ((Num.last _).add ((hn.up _).up _))).congr (by
      intro x; induction m x with
      | zero => rfl
      | succ j ih => rw [Nat.mul_succ,← ih])

theorem Num.ite {p : α → Prop} [DecidablePred p] (h : D A p) (hn : Num A n) (hm : Num A m) :
    Num A (fun a => if p a then n a else m a) := by
  apply Num.of_def
  apply (((h.up _).and ((Num.last A).eq (hn.up _))).or
    ((h.not.up _).and ((Num.last A).eq (hm.up _)))).congr
  intro a
  split <;> simp_all

theorem Num.pair (hn : Num A n) (hm : Num A m) : Num A (fun x => Nat.pair (n x) (m x)) :=
  Num.ite (hn.lt hm) ((hm.mul hm).add hn) (((hn.mul hn).add hn).add hm)

theorem Num.left (hn : Num A n) : Num A (fun x => (n x).unpair.1) := by
  apply Num.of_def
  apply (D.some (N Z) ((((Num.last A).up _).pair (Num.last _)).eq ((hn.up _).up _))).congr
  intro x
  constructor
  · rintro ⟨b,h⟩
    exact (by rw [← h,Nat.unpair_pair])
  · intro e
    exact ⟨(n x.1).unpair.2, by rw [e,Nat.pair_unpair]⟩

theorem Num.right (hn : Num A n) : Num A (fun x => (n x).unpair.2) := by
  apply Num.of_def
  apply (D.some (N Z) (((Num.last _).pair ((Num.last A).up _)).eq ((hn.up _).up _))).congr
  intro x
  constructor
  · rintro ⟨b,h⟩
    exact (by rw [← h,Nat.unpair_pair])
  · intro e
    exact ⟨(n x.1).unpair.1, by rw [e,Nat.pair_unpair]⟩
end IU823

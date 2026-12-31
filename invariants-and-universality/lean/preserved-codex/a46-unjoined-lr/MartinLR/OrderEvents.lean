import MartinLR.Alphabet

/-! Each finite outcome of the upper program is witnessed by strict
decisions and the first verified computation. The event never asserts
totality, even on other inputs at the same oracle. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR
open Classical Computes RR.Internal.Chart RR.Internal.Consumer
open FirstJump.Internal.Shifted (Regular present presentVarD Decided decidedD regular_decides
  Refines stable_decisions join_window)
universe u
variable {M : Model.{u}} {b B m r s t v x y : Real M} {d e g i j n q w : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z U : Γ → Real M} {I J K : Γ → N M}
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

def Receipt (x : Real M) (e n q : N M) :=
  Finite.Verified x (lo q) ∧ Finite.Row (lo q) e n (hi q)

theorem receiptD (x : RV C X) (e : Num C I) (n : Num C J) (q : Num C K) :
    D C (fun z => Receipt (X z) (I z) (J z) (K z)) :=
  (Finite.validD x q.lo).and (Finite.rowD q.lo e n q.hi)

theorem firstReceiptD (x : RV C X) (e : Num C I) (n : Num C J) (q : Num C K) :
    D C (fun z => Machine.Smallest (Receipt (X z) (I z) (J z)) (K z)) := by
  apply D.and (receiptD x e n q)
  apply D.allN
  let j := Num.norm (V.last C)
  exact (j.lt q.up).imp (receiptD x.up e.up n.up j).neg

theorem receipt_local (e n : N M) (a : Agree x y q) :
    Receipt x e n q ↔ Receipt y e n q :=
  and_congr (Joint.verified_local (a.mono (ll (lo_le _) (lo_le _)))) Iff.rfl

theorem first_receipt_local (a : Agree x y q) (f : Machine.Smallest (Receipt x e n) q) :
    Machine.Smallest (Receipt y e n) q :=
  ⟨(receipt_local e n a).mp f.1,fun j l t => f.2 j l ((receipt_local e n (a.mono (.inr l))).mpr t)⟩

def Emits (b B m : Real M) (e n g : N M) (s : Real M) :=
  ∃ q d, Decided B s q d ∧ Machine.Smallest (Receipt (join (present b B s) m) e n) q ∧
    Weighted.Ordering n (hi q) ∧ normalizeOrder n (hi q) = g

theorem emitsD (a : RV C X) (c : RV C Y) (h : RV C Z) (e : Num C I)
    (n : Num C J) (g : Num C K) (s : RV C U) :
    D C (fun z => Emits (X z) (Y z) (Z z) (I z) (J z) (K z) (U z)) := by
  apply D.exN; apply D.exN
  let q := (Num.norm (V.last C)).up
  let d := Num.norm (V.last C.up)
  have u := (presentVarD a c s).join h
  exact (decidedD c.up.up s.up.up q d).and ((firstReceiptD u.up.up e.up.up n.up.up q).and
    ((Weighted.orderingD n.up.up q.hi).and ((normalizeOrderD n.up.up q.hi).eq g.up.up)))

theorem Emits.letter (a : Emits b B m e n g s) : Letter n g := by
  obtain ⟨q,_,_,_,o,rfl⟩ := a
  exact normalize_letter o

theorem Emits.unique (a : Emits b B m e n g s) (u : Emits b B m e n i s) : g = i := by
  obtain ⟨q,_,_,f,_,rfl⟩ := a
  obtain ⟨z,_,_,l,_,rfl⟩ := u
  rw [Machine.Smallest.eq f l]

theorem Emits.window (p : Coordinates B) (l : Emits b B m e n g s) :
    ∃ k, ∀ b' T m' s', Coordinates T → Agree b b' k → Refines k B T →
      Agree m m' k → Agree s s' k → Emits b' T m' e n g s' := by
  obtain ⟨q,d,c,u,v,r⟩ := l
  obtain ⟨k,h⟩ := stable_decisions p c
  refine ⟨plus k (plus q d),fun b' T m' s' a f j w t => ?_⟩
  have y := ll (leP q d) (leQ k _)
  obtain ⟨z,o⟩ := h T s' a (fun _ i => j _ (tll i (leP _ _)))
    (t.mono (ll (leQ _ _) (leQ _ _)))
  have A : Agree (join (present b B s) m) (join (present b' T s') m') q :=
    join_window (join_window (f.mono y) (join_window (t.mono y) o)) (w.mono y)
  exact ⟨q,d,z,first_receipt_local A u,v,r⟩

theorem emits_iff {f : Fn M} (p : Coordinates B) (l : Regular B s)
    (u : Finite.Implements (join (present b B s) m) e f) :
    Emits b B m e n g s ↔ Weighted.Ordering n (f n) ∧ normalizeOrder n (f n) = g := by
  constructor
  · rintro ⟨q,_,_,h,o,a⟩
    have eq : f n = hi q := (u _ _).mp ⟨lo q,h.1⟩
    rw [eq]; exact ⟨o,a⟩
  rintro ⟨o,a⟩
  obtain ⟨t,w,v⟩ := (u n _).mpr rfl
  obtain ⟨q,h⟩ := Machine.least (P:=Receipt (join (present b B s) m) e n)
    (receiptD (RV.const _) (Num.const _) (Num.const _) (Num.norm (V.root M)))
    ⟨cp t (f n),by simp only [Receipt,lo_cp,hi_cp]; exact ⟨w,v⟩⟩
  obtain ⟨d,z⟩ := regular_decides p l q
  have eq : f n = hi q := (u _ _).mp ⟨lo q,h.1⟩
  exact ⟨q,d,z,h,eq ▸ o,by rw [← eq]; exact a⟩

theorem RankRun.emits {f : Fn M} (p : Coordinates B) (l : Regular B s)
    (a : RankRun b B m t v i s r f) (n : N M) :
    Emits b B m (lo (hi i)) n (normalizeOrder n (f n)) s :=
  (emits_iff p l a.2.2.1).mpr ⟨a.2.2.2.1 n,rfl⟩

end MartinLR

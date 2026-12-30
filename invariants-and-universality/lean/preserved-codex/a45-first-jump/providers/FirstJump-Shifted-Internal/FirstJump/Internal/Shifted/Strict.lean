import FirstJump.Internal.Shifted.Paid
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open RR.Internal.Chart RR.Internal.Consumer Computes
variable {B b X Y r s t a c m : Real M} {n v k₀ : N M}


open IU8114.Oracle Listing.Lottery.Shift
variable {u : Real M} {d e j₀ : N M} {p q : Γ → Real M}

def Decided (B s : Real M) (d e : N M) :=
  ∀ i, i < d → Sees B i 0 s e ∨ Sees B i 1 s e

theorem decidedD (b : RV A x) (r : RV A y) (l : Num A i) (a : Num A j) :
    D A (fun t => Decided (x t) (y t) (i t) (j t)) := by
  apply D.allN
  let z := Num.norm (V.last A)
  exact (z.lt l.up).imp ((seesVarD b.up z 0 r.up a.up).or (seesVarD b.up z 1 r.up a.up))

theorem regular_decides (p : Coordinates B) (v : Regular B s) (d : N M) :
    ∃ e, Decided B s d e := by
  apply D.ind (r:=fun k => ∃ e, Decided B s k e) _ _ _ d
  · apply D.exN
    exact decidedD (RV.const _) (RV.const _) (Num.norm (V.root M)).up (Num.norm (V.last _))
  · exact ⟨0,fun _ h => (lt0 _ h).elim⟩
  rintro k ⟨e,h⟩
  have t : ∃ l, Sees B k 0 s l ∨ Sees B k 1 s l := by
    rcases v k with ⟨l,f⟩|⟨l,f⟩
    · exact ⟨l,.inl f⟩
    exact ⟨l,.inr f⟩
  obtain ⟨l,f⟩ := t
  refine ⟨plus e l,fun i g => ?_⟩
  rcases ltS.mp g with rfl|a
  · exact f.imp (persists p (leQ _ _)) (persists p (leQ _ _))
  exact (h i a).imp (persists p (leP _ _)) (persists p (leP _ _))

/-- Basic neighborhoods of strict-coordinate records use positive
information only. Requiring equality of the whole record prefix would
give a different topology at dyadic ties. -/
def Refines (m : N M) (B T : Real M) := ∀ i, i < m → bit B i = 1 → bit T i = 1

theorem ask_in (s : Real M) (e t : N M) : Inside (fun i => ask i t s e) := by
  have y := (askPC (M:=M) ident (kon t) (kon (Cyl s e)) (kon e)).1
  have g : (fun i => ask i t (sample (Cyl s e)) e) = (fun i => ask i t s e) := by
    funext i
    rw [ask,ask,←path_local (agreeCyl (sample_mem _))]
  exact g ▸ y

theorem preserves (s : Real M) (d e z : N M) :
    ∃ k, ∀ B T r : Real M, Refines k B T → Agree s r e →
      ∀ i, i < d → Sees B i z s e → Sees T i z r e := by
  obtain ⟨k,h⟩ := finite_bound (ask_in s e z) d
  refine ⟨S k,fun _ _ _ u a i g y => ?_⟩
  rw [Sees,ask,←path_local a]
  exact u _ (ltS.mpr (h _ g)) y

theorem stable_decisions (p : Coordinates B) (l : Decided B s d e) :
    ∃ k, ∀ T r, Coordinates T → Refines k B T → Agree s r e →
      Decided T r d e ∧ Agree (answer B s) (answer T r) d := by
  obtain ⟨i,f⟩ := preserves s d e 0
  obtain ⟨j,g⟩ := preserves s d e 1
  refine ⟨plus i j,fun T r a y h => ?_⟩
  have u := f B T r (fun _ t => y _ (tll t (leP _ _))) h
  have v := g B T r (fun _ t => y _ (tll t (leQ _ _))) h
  refine ⟨fun z b => (l z b).imp (u z b) (v z b),fun z b => ?_⟩
  rcases l z b with w|w
  · exact ((canonical_valid p s z e).1 w).trans ((canonical_valid a r z e).1 (u z b w)).symm
  exact ((canonical_valid p s z e).2 w).trans ((canonical_valid a r z e).2 (v z b w)).symm

def Success (b B m u : Real M) (a n w : N M) (s : Real M) :=
  Decided B s (lo w) (hi w) ∧ Paid (join (present b B s) m) a n (lo w) ∧
    Seen (join (present b B s) m) (cp 0 a) n (lo w) u

def Raw (b B m u : Real M) (a n : N M) (s : Real M) :=
  ∃ w, Success b B m u a n w s

theorem successD (b : RV A x) (B : RV A y) (m : RV A z) (u : RV A p)
    (a : Num A i) (n : Num A j) (w : Num A k) (s : RV A q) :
    D A (fun r => Success (x r) (y r) (z r) (p r) (i r) (j r) (k r) (q r)) := by
  have l := (presentVarD b B s).join m
  exact (decidedD B s w.lo w.hi).and ((paidD l a n w.lo).and (seenVarD l a n w.lo u))

theorem rawD (b : RV A x) (B : RV A y) (m : RV A z) (u : RV A p)
    (a : Num A i) (n : Num A j) (s : RV A q) :
    D A (fun r => Raw (x r) (y r) (z r) (p r) (i r) (j r) (q r)) := by
  apply D.exN
  exact successD b.up B.up m.up u.up a.up n.up (Num.norm (V.last A)) s.up

theorem join_window {t' : Real M} (p : Agree b B d) (q : Agree t t' d) :
    Agree (join b t) (join B t') d :=
  (Listing.Lottery.Shift.Energy.join_agree p q).mono (leP _ _)

theorem success_open {w : N M} (p : Coordinates B) (l : Success b B m u j₀ n w s) :
    ∃ k, ∀ b' T m' u' r, Coordinates T → Agree b b' k → Refines k B T →
      Agree m m' k → Agree u u' k → Agree s r k → Success b' T m' u' j₀ n w r := by
  obtain ⟨k,h⟩ := stable_decisions p l.1
  refine ⟨plus k (plus (lo w) (hi w)),fun b' T m' u' r a f g v q t => ?_⟩
  have y := ll (leP (lo w) (hi w)) (leQ k _)
  obtain ⟨z,o⟩ := h T r a (fun _ i => g _ (tll i (leP _ _)))
    (t.mono (ll (leQ _ _) (leQ _ _)))
  have e : Agree (join (present b B s) m) (join (present b' T r) m') (lo w) := join_window (join_window (f.mono y) (join_window (t.mono y) o)) (v.mono y)
  have d := Joint.seen_local e j₀ n
  refine ⟨z,?_,?_⟩
  · unfold Paid
    rw [← d];exact l.2.1
  rw [← d]
  exact seenL _ _ _ _ _ _ (q.mono y) l.2.2

theorem raw_open (p : Coordinates B) (l : Raw b B m u j₀ n s) :
    ∃ k, ∀ b' T m' u' r, Coordinates T → Agree b b' k → Refines k B T →
      Agree m m' k → Agree u u' k → Agree s r k → Raw b' T m' u' j₀ n r := by
  obtain ⟨w,z⟩ := l
  obtain ⟨k,h⟩ := success_open p z
  exact ⟨k,fun _ _ _ _ _ a f g v q t => ⟨w,h _ _ _ _ _ a f g v q t⟩⟩

theorem raw_price (b B s m : Real M) (a n : N M) :
    Thin (fun u => Raw b B m u a n s) (S n) :=
  (trimmed_price (join (present b B s) m) a n).sub (fun _ ⟨_,_,q⟩ => ⟨_,q⟩)

theorem raw_exact (p : Coordinates B) (v : Regular B s)
    (h : Thin (level (join (present b B s) m) j₀ n) (S n)) :
    Raw b B m u j₀ n s ↔ level (join (present b B s) m) j₀ n u := by
  constructor
  · rintro ⟨w,_,_,g⟩
    exact (seen_iff ..).mpr ⟨lo w,g⟩
  intro f
  obtain ⟨d,t⟩ := (seen_iff ..).mp f
  obtain ⟨e,q⟩ := regular_decides p v d
  exact ⟨cp d e,by rw [Success,lo_cp,hi_cp];exact ⟨q,paid_all _ _ h d,t⟩⟩

end FirstJump.Internal.Shifted

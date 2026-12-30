import FirstJump.Majorants.Joint
/-! A joint open code is a tape of marked finite rectangles. At a marked entry
`cp h w`, w contains a base cylinder, a list of strict chart tests, a pair
cylinder and a seed cylinder. Seed is the free tail after conditioning on C. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Majorants.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {X Y : Γ → Real M}
variable {m n x y z w a c h d l r s t p q : N M} {E b U Z α β : Real M} {f g : Fn M}


def baseWord (w : N M) := lo w
def tests (w : N M) := lo (hi w)
def pairWord (w : N M) := lo (hi (hi w))
def seedWord (w : N M) := hi (hi (hi w))

def Live (E b Z : Real M) (h w : N M) :=
  bit E (cp h w) = 1 ∧ InCyl b (baseWord w) ∧ Shows (tests w) Z

def Hit (w : N M) (x s : Real M) :=
  InCyl x (pairWord w) ∧ InCyl s (seedWord w)

def Event (E b Z : Real M) (h : N M) (x s : Real M) :=
  ∃ w, Live E b Z h w ∧ Hit w x s

def Fits (n w : N M) :=
  w < n ∧ ev (lo (pairWord w)) ≤ n ∧ ev (lo (seedWord w)) ≤ n

def Trial (E b Z : Real M) (h n : N M) (y : Real M) :=
  ∃ w, Fits n w ∧ Live E b Z h w ∧ Hit w (pairPart y) (seedPart y)

def Part (E b Z : Real M) (h n : N M) (x : Real M) (m : N M) (y : Real M) :=
  strip x m y ∧ Trial E b Z h n y

def mass (E b Z : Real M) (h n : N M) (x : Real M) (m : N M) :=
  stretch (size (Part E b Z h n x m) n) m

def Fiber (E b Z : Real M) (h n : N M) (x s : Real M) :=
  Trial E b Z h n (join x s)

theorem liveD {B : Γ → Real M} (E : Real M) (u : RV A B) (v : RV A X) (a : Num A i)
    (b : Num A j) : D A (fun z => Live E (B z) (X z) (i z) (j z)) :=
  ((bitD (RV.const _) (a.cp b)).eq (Num.const _)).and
    ((inCylD u b.lo).and (Consumer.showsD b.hi.lo v))

theorem fitsD (a : Num A i) (b : Num A j) : D A (fun z => Fits (i z) (j z)) :=
  let l := b.hi.hi.lo.lo
  let r := b.hi.hi.hi.lo
  (b.lt a).and (((l.add l).le a).and ((r.add r).le a))

theorem trialD {B : Γ → Real M} (E : Real M) (u : RV A B) (v : RV A X) (a : Num A i)
    (b : Num A j) (y : RV A Y) : D A (fun z => Trial E (B z) (X z) (i z) (j z) (Y z)) :=
  let w := Num.norm (V.last A)
  D.exN ((fitsD b.up w).and ((liveD E u.up v.up a.up w).and
    ((inCylD (pairD y.up) w.hi.hi.lo).and (inCylD (seedD y.up) w.hi.hi.hi))))

theorem trialR (E b Z : Real M) (h n : N M) : Region M (Trial E b Z h n) :=
  fun y => trialD _ (RV.const _) (RV.const _) (Num.const _) (Num.const _) y

theorem trialL (E b Z : Real M) (h n : N M) : Local n (Trial E b Z h n) :=
  fun _ _ v ⟨w,r,p,q,s⟩ => ⟨w,r,p,q.transfer (pair_agree v r.2.1),s.transfer (seed_agree v r.2.2)⟩

theorem partR (E b Z : Real M) (h n : N M) (x : Real M) (m : N M) :
    Region M (Part E b Z h n x m) :=
  fun y => (stripR x m y).and (trialR E b Z h n y)

theorem partL (E b Z : Real M) (h : N M) (x : Real M) (v : ev m ≤ n) :
    Local n (Part E b Z h n x m) :=
  fun _ _ p q => ⟨(stripL x m).upward v _ _ p q.1,trialL E b Z h n _ _ p q.2⟩

theorem massD {B : Γ → Real M} {l : Γ → N M} (E : Real M) (u : RV A B)
    (v : RV A X) (a : Num A i) (b : Num A j) (x : RV A Y) (d : Num A l) :
    Num A (fun z => mass E (B z) (X z) (i z) (j z) (Y z) (l z)) := by
  apply stretchD _ d
  apply countD (P:=fun z => slice (Part E (B z) (X z) (i z) (j z) (Y z) (l z)) (j z))
  apply D.exR
  let y := RV.view (V.last A.up)
  exact ((Num.norm (V.last A)).up.eq (cylD y b.up.up)).and
    ((agreeD x.up.up (pairD y) d.up.up).and (trialD _ u.up.up v.up.up a.up.up b.up.up y))

theorem fiberR (E b Z : Real M) (h n : N M) (x : Real M) :
    Region M (Fiber E b Z h n x) := fun y => trialR _ _ _ _ _ ((RV.const x).join y)

theorem fiberL (E b Z : Real M) (h n : N M) (x : Real M) :
    Local n (Fiber E b Z h n x) := by
  intro s t r p
  obtain ⟨w,d,u,v⟩ := p
  refine ⟨w,d,u,?_⟩
  rw [pair_join,seed_join] at v ⊢
  exact ⟨v.1,v.2.transfer (r.mono (ll (leP _ _) d.2.2))⟩

theorem event_iff (E b Z : Real M) (h : N M) (x s : Real M) :
    Event E b Z h x s ↔ ∃ n, Fiber E b Z h n x s := by
  constructor
  · rintro ⟨w,v,h⟩
    let l := ev (lo (pairWord w))
    let r := ev (lo (seedWord w))
    refine ⟨plus (S w) (plus l r),w,
      ⟨tll (next _) (leP _ _),ll (leP _ _) (leQ _ _),ll (leQ _ _) (leQ _ _)⟩,v,?_⟩
    rwa [pair_join,seed_join]
  rintro ⟨_,w,_,v,h⟩
  rw [pair_join,seed_join] at h
  exact ⟨_,v,h⟩

theorem trial_mono (v : n ≤ l) (u : ∀ w, w < n → Live E b Z h w → Live E b U h w) :
    ∀ y, Trial E b Z h n y → Trial E b U h l y :=
  fun _ ⟨w,⟨i,j,k⟩,d,s⟩ => ⟨w,⟨tll i v,ll j v,ll k v⟩,u _ i d,s⟩

theorem mass_cap (E b Z : Real M) (h : N M) (x : Real M) (v : ev m ≤ n) :
    mass E b Z h n x m ≤ pow n :=
  ll (stretch_mono _ (size_mono (partR _ _ _ _ _ _ _) (stripR _ _) _ (fun _ a => a.1)))
    (strip_cap x v)

theorem mass_copy (E b Z : Real M) (h n : N M) (u : Agree α β m) :
    mass E b Z h n α m = mass E b Z h n β m := by
  have e : strip α m = strip β m := by
    funext y
    exact propext ⟨fun t i l => (u i l).symm.trans (t i l),fun t i l => (u i l).trans (t i l)⟩
  have f : Part E b Z h n α m = Part E b Z h n β m := by
    funext y
    rw [Part,Part,e]
  rw [mass,mass,f]

theorem mass_split {X Y : Real M} (E b Z : Real M) (h : N M) (l : ev (S m) ≤ n)
    (u : Agree α X m) (v : Agree α Y m) (z : bit X m = 0) (o : bit Y m = 1) :
    plus (mass E b Z h n X (S m)) (mass E b Z h n Y (S m)) =
      ev (mass E b Z h n α m) := by
  have e : size (Part E b Z h n α m) n =
      plus (size (Part E b Z h n X (S m)) n) (size (Part E b Z h n Y (S m)) n) := by
    apply size_add (partR _ _ _ _ _ _ _) (partR _ _ _ _ _ _ _) (partL _ _ _ _ _ l)
    · exact fun _ t g => nz (o.symm.trans ((g.1 _ (next _)).trans
        ((t.1 _ (next _)).symm.trans z)))
    intro t
    constructor
    · rintro ⟨ag,p⟩
      have d : bit (pairPart t) m = 0 ∨ bit (pairPart t) m = 1 := by unfold bit;split <;> simp
      rcases d with d|d
      · exact .inl ⟨fun i hi => (ltS.mp hi).elim (by rintro rfl;exact z.trans d.symm)
          (fun g => (u i g).symm.trans (ag i g)),p⟩
      exact .inr ⟨fun i hi => (ltS.mp hi).elim (by rintro rfl;exact o.trans d.symm)
        (fun g => (v i g).symm.trans (ag i g)),p⟩
    rintro (⟨p,d⟩|⟨p,d⟩)
    · exact ⟨fun i g => (u i g).trans (p i (trans g (next _))),d⟩
    exact ⟨fun i g => (v i g).trans (p i (trans g (next _))),d⟩
  rw [mass,mass,mass,← stretch_add,← e,stretch_s]
  rfl

end FirstJump.Majorants.Internal

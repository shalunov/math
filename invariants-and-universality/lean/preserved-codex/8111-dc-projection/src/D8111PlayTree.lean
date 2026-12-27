import D8111Counter

/-! Prefix tests for nonemptiness of an arbitrary real code on plays.
A single path contains both moves and the unique Boolean certificate.
A test at w,i is performed as soon as all its coordinates are visible. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

variable {r : Real M} {f g : Fn M} {n w i₀ : N M}
def Check (a i : N M) (P : Prop) :=
  (a ≠ 0 → i = pred a → P) ∧ (a = 0 ∨ i < pred a → ¬ P)
theorem stamp_checks {P : N M → Prop} {a : N M} :
    Stamp P a ↔ ∀ i, Check a i (P i) := by
  constructor
  · intro h i
    refine ⟨fun e m => m.symm ▸ (h.2 e).1,?_⟩
    rintro (b|b)
    · exact h.1 b i
    by_cases e : a = 0
    · exact h.1 e i
    exact (h.2 e).2 i b
  intro h
  exact ⟨fun b i => (h i).2 (.inl b),fun e => ⟨(h _).1 e rfl,fun i b => (h i).2 (.inr b)⟩⟩

def width (r : Real M) (w i : N M) :=
  S (cp (depth (tag r w)) (cp w (cp (child w i) (child w 0))))
def localCheck (r : Real M) (f : Fn M) (w i : N M) :=
  Check (rightSeq f w) i
    (reason (playBasis M) (decoded (leftSeq f)) (tag r w) w (pos (rightSeq f)) i)
def Accepts (r : Real M) (f : Fn M) :=
  pos (rightSeq f) (nilW M) ∧ ∀ w i, localCheck r f w i
def Viable (r : Real M) (s : N M) :=
  (nilW M < lo s → pos (rightSeq (look s)) (nilW M)) ∧
    ∀ w i, width r w i ≤ lo s → localCheck r (look s) w i

theorem widthD (h : RV A x) (d : Num A i) (u : Num A j) :
    Num A (fun v => width (x v) (i v) (j v)) :=
  (((tagD h d).hi.pred.lo).cp (d.cp ((childD d u).cp (childD d (Num.const 0))))).s
theorem localD (h : RV A x) (a : FnV A t) (d : Num A i) (u : Num A j) :
    D A (fun v => localCheck (x v) (t v) (i v) (j v)) := by
  let b := rightD a
  let k := b.call d
  have p : D A (fun v => reason (playBasis M) (decoded (leftSeq (t v)))
      (tag (x v) (i v)) (i v) (pos (rightSeq (t v))) (j v)) := by
    apply reasonD _ (decodedD (leftD a)) (tagD h d) d u
    · exact ((b.call (childD d u)).eq (Num.const _)).neg
    exact ((b.call (childD d (Num.const _))).eq (Num.const _)).neg
  exact ((k.eq (Num.const _)).neg.imp ((u.eq k.pred).imp p)).and
    (((k.eq (Num.const _)).or (u.lt k.pred)).imp p.neg)
theorem lookupD (h : Num A i) : FnV A (fun v => look (i v)) :=
  h.up.look (Num.norm (V.last A))
theorem viableD (h : RV A x) (d : Num A i) : D A (fun v => Viable (x v) (i v)) := by
  apply D.and ((Num.const (nilW M)).lt d.lo |>.imp
    (((rightD (lookupD d)).call (Num.const (nilW M))).eq (Num.const 0)).neg)
  apply D.allN; apply D.allN
  let y := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  exact ((widthD h.up.up y j).le d.lo.up.up).imp (localD h.up.up (lookupD d.up.up) y j)

theorem local_same (u : Inside f) (v : Inside g) (t : Prefix f g (width r w i₀)) :
    localCheck r f w i₀ ↔ localCheck r g w i₀ := by
  let l := depth (tag r w)
  let b := cp w (cp (child w i₀) (child w 0))
  have dl : l ≤ S (cp l b) := ll (cpL _ _) (le_of_lt (next _))
  have db : b < S (cp l b) := ltS.mpr (cpR _ _)
  have eq (j) (a : j ≤ b) : rightSeq f j = rightSeq g j :=
    congrArg hi (t j (llt a db))
  have near : (plays M).near (unmix (left_in u)) (unmix (left_in v)) l :=
    ⟨fun j d => congrArg lo (congrArg lo (t j (tll d dl))),
     fun j d => congrArg hi (congrArg lo (t j (tll d dl)))⟩
  have cy : CylTest (playBasis M) (decoded (leftSeq f)) (hi (tag r w)) ↔
      CylTest (playBasis M) (decoded (leftSeq g)) (hi (tag r w)) :=
    cylinder_congr (playBasis M) (v:=unmix (left_in u)) (w:=unmix (left_in v)) _ near
  simp only [localCheck,reason,pos,cy,eq w (cpL _ _),
    eq (child w i₀) (ll (cpL _ _) (cpR _ _)),eq (child w 0) (ll (cpR _ _) (cpR _ _))]

theorem lookup_in (w : N M) : Inside (look w) :=
  (lookupD (A:=base M) (Num.const w)).internal M.empty

theorem viable_of_accepts (u : Inside f) (h : Accepts r f) (b : Begins w f) : Viable r w := by
  constructor
  · intro a
    rw [pos,rightSeq,b _ a]
    exact h.1
  intro j i d
  exact (local_same (lookup_in w) u (fun k e => b k (tll e d))).mpr (h.2 j i)

theorem accepts_of_limit (u : Inside f)
    (d : ∀ n : N M, ∃ w : N M, n ≤ lo w ∧ Begins w f ∧ Viable r w) :
    Accepts r f := by
  constructor
  · obtain ⟨w,a,b,h⟩ := d (S (nilW M))
    have e := h.1 (Sle.mp a)
    rwa [pos,rightSeq,b _ (Sle.mp a)] at e
  intro w i
  obtain ⟨q,a,b,h⟩ := d (width r w i)
  exact (local_same (lookup_in q) u (fun k e => b k (tll e a))).mp (h.2 w i a)

end IU8111DC

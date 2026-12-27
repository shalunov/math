import IU8111Upper
/-! The ban player moves first, corresponding to II in the manuscript.
Move zero is a mask. Subsequent moves give the response bit and a clopen
specified by a level and a pair of masks. The difference is evaluated on
the indicated level. This lets a player transmit two consecutive clopen
names without needing an oracle for a code-normalization function. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace IU8111
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {t v : Γ → Fn M}


def Diff (d : N M) (r : Real M) :=
  Banned (lo (hi d)) r ∧ ¬ Banned (hi (hi d)) r

def clip (d : N M) := minim (fun m => ExactMask m (lo d) (Diff d))

theorem clipD (p : Num A i) : Num A (fun a => clip (i a)) := by
  apply minD
  apply D.allN
  let w := Num.norm (V.last A.up)
  apply D.iff (maskD (Num.norm (V.last A)).up w)
  apply D.exR
  let r := RV.view (V.last A.up.up)
  exact (w.up.eq (cylD r p.lo.up.up.up)).and
    ((bannedD p.hi.lo.up.up.up r).and (bannedD p.hi.hi.up.up.up r).neg)

theorem clip_spec (d : N M) : ExactMask (clip d) (lo d) (Diff d) := by
  have l : Region M (Diff d) := fun r =>
    (bannedD (Num.const _) r).and (bannedD (Num.const _) r).neg
  apply (min_spec (P:=fun m => ExactMask m (lo d) (Diff d)) _ (exact_mask l _)).1
  intro Γ A i u
  apply D.allN
  exact (maskD u.up (Num.norm (V.last A))).iff (sliceD l (Num.const _) (Num.norm (V.last A)))

def rate (k i : N M) := plus (plus k (S i)) (S i)
def later (p : Fn M) (i : N M) := clip (hi (p (S i)))
def responseBits (p : Fn M) (i : N M) := lo (p (S i))
def outcome (p q : Fn M) := join (tape q) (tape (responseBits p))

def LegalPlay (k a : N M) (p : Fn M) :=
  Cap (finiteOpen (p 0)) k a ∧ ∀ i, Legal (later p i) (rate k i)

def Trapped (p : Fn M) (r : Real M) :=
  Banned (p 0) r ∨ ∃ i, Banned (later p i) r

def Stops (M : Model.{u}) (F : M.obj) (k a : N M) (p q : Fn M) :=
  LegalPlay k a p ∧ ∀ r, Member M F (outcome p q) r → Trapped p r

def Blocks (M : Model.{u}) (F : M.obj) (k a : N M) (s : Fn M) :=
  ∀ p q, Inside p → Inside q → PlaysI s p q → Stops M F k a p q

/-- Quantification over raw internal graph parameters includes every
internal function, with a harmless totalized value on malformed graphs. -/
def Escapes (M : Model.{u}) (F : M.obj) (k a : N M) (s : Fn M) :=
  ∀ g h : M.obj, PlaysII s (val M g) (val M h) →
    ¬ Stops M F k a (val M g) (val M h)

def Decided (M : Model.{u}) (F : M.obj) (k a : N M) :=
  (∃ s, Inside s ∧ Blocks M F k a s) ∨ (∃ s, Inside s ∧ Escapes M F k a s)

theorem laterD (u : FnV A t) (a : Num A i) :
    Num A (fun z => later (t z) (i z)) := clipD (u.call a.s).hi

theorem legalD (p : Num A i) (q : Num A j) (u : FnV A t) :
    D A (fun z => LegalPlay (i z) (j z) (t z)) := by
  apply D.and (capD (finiteOpenD (u.call (Num.const 0))) p q)
  apply D.allN
  let n := Num.norm (V.last A)
  exact boundD (finiteOpenD (laterD u.up n)) ((p.up.add n.s).add n.s)

theorem stopsD (F : M.obj) (p : Num A i) (q : Num A j) (u : FnV A t) (w : FnV A v) :
    D A (fun z => Stops M F (i z) (j z) (t z) (v z)) := by
  apply D.and (legalD p q u)
  have z : FnV A (fun a => responseBits (t a)) :=
    (u.up.call (Num.norm (V.last A)).s).lo
  apply D.allR
  let r := RV.view (V.last A)
  apply D.imp (memberD F (w.tape.join z.tape).up r)
  apply D.or (bannedD (u.up.call (Num.const 0)) r)
  apply D.exN
  exact bannedD (laterD u.up.up (Num.norm (V.last _))) r.up

theorem escapesD (F : M.obj) (p : Num A i) (q : Num A j) (u : FnV A t) :
    D A (fun z => Escapes M F (i z) (j z) (t z)) := by
  apply D.all; apply D.all
  let f := FnV.rd (V.last A).up
  let g := FnV.rd (V.last A.up)
  apply D.imp _ (stopsD F p.up.up q.up.up f g).neg
  apply D.allN
  let n := Num.norm (V.last A.up.up)
  exact (g.up.call n).eq
    (u.up.up.up.call ((n.cp (Num.history f.up g.up n)).cp (f.up.call n)))

theorem decide_ad (ad : AD M) (F : M.obj) (k a : N M) : Decided M F k a := by
  have d : PayDef M (Stops M F k a) :=
    fun u v => stopsD F (Num.const k) (Num.const a) (FnV.rd u) (FnV.rd v)
  rcases determine ad d with h | ⟨s,hs,w⟩
  · exact .inl h
  exact .inr ⟨s,hs,fun g h => w _ _ (fnVal M g) (fnVal M h)⟩

variable {o s p q : Fn M}

theorem computeRunI (h : Computes o s) (u : Computes o q) :
    Computes o (runI s q) := by
  open Computes in
    have c : Computes o (stateI s q) :=
      loop (s:=fun _ => stepI s q) ident (kon 0)
        (ident.right.right.pair ((h.ap (ident.right.left.pair ident.right.right)).pair
          (u.ap ident.right.left)))
    exact h.ap (ident.pair c)

theorem computeRunII (h : Computes o s) (u : Computes o p) :
    Computes o (runII s p) := by
  open Computes in
    have c : Computes o (stateII s p) :=
      loop (s:=fun _ => stepII s p) ident (kon 0)
        (ident.right.right.pair ((u.ap ident.right.left).pair
          (h.ap ((ident.right.left.pair ident.right.right).pair (u.ap ident.right.left)))))
    exact h.ap ((ident.pair c).pair u)

theorem tape_id (r : Real M) : tape (bit r) = r :=
  Real.by_bit fun n => ((bitIn r).bit_tape n).trans (bit_bool _ _)

theorem tape_le {r : Real M} (h : Computes (bit r) p) : TLe (tape p) r :=
  h.bool.cong fun i => (h.1.bit_tape i).symm

theorem run_degree {r : Real M} (h : Computes (bit r) s) :
    degree (outcome (runI s (bit r)) (bit r)) = degree r := by
  have u : Computes (bit r) (responseBits (runI s (bit r))) :=
    ((computeRunI h (Computes.self (bitIn r))).ap Computes.ident.succ).left
  rw [outcome,tape_id,degree_eq]
  exact ⟨join_le (TLe.refl r) (tape_le u),join_l _ _⟩

theorem escape_degree {r : Real M} (h : Computes (bit r) s) (u : Computes (bit r) p)
    (v : responseBits p = bit r) :
    degree (outcome p (runII s p)) = degree r := by
  rw [outcome,v,tape_id,degree_eq]
  exact ⟨join_le (tape_le (computeRunII h u)) (TLe.refl r),join_r _ _⟩

end IU8111

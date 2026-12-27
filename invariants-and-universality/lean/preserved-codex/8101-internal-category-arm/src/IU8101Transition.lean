import IU8101GoodStep

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace Category
variable {X Dm C R E W O U L x y z t : M.obj} {h n m : N M}
open ProductSpace

theorem tailV {i : Γ → N M} (k : Num A i) : V A (fun z => tail (i z)) := by
  unfold tail Chart.part
  apply V.pick (V.const _)
  repeat' first | with_reducible apply prefixV | fo2

theorem pasteV {I x y : Γ → M.obj} (l : V A I) (u : V A x) (v : V A y) :
    V A (fun a => patch M (I a) (y a) (x a)) := by
  unfold patch tab
  apply V.pick (V.const _)
  apply D.all
  apply D.iff ((V.last _).mem (V.last _).up)
  apply D.ex
  let i := V.last A.up.up
  exact (i.mem (V.const _)).and ((V.last _).up.eq (i.ord
    (V.ite (i.mem l.up.up.up) (u.up.up.up.rd i) (v.up.up.up.rd i))))

theorem goodD (X Dm C W : M.obj) {i : Γ → N M} {x : Γ → M.obj} (u : Num A i) (v : V A x) :
    D A (fun z => Good M X Dm C W (i z) (x z)) := by
  let B := full M X Dm C
  apply D.neg
  apply B.smallBlockD (P:=fun z => B.Sec (initial M (i z).v) W (x z)) (tailV u)
  exact (restV (V.const _) (pasteV (prefixV u.up.up.v) v.up.up (V.last _))).mem (V.const W)

theorem eligibleV (X Dm C W L : M.obj) {i j : Γ → N M} (u : Num A i) (v : Num A j) :
    V A (fun z => Eligible M X Dm C W L (i z) (j z)) := by
  unfold Eligible Chart.part
  apply V.pick (V.const _)
  apply D.all
  let x := V.last A.up
  exact (x.mem (V.last _).up).iff ((x.mem (partV X (prefixV v.up.up.v))).and
    ((x.mem ((V.const L).rd (u.up.up.cp v.up.up).v)).and (goodD X Dm C W v.up.up x)))

theorem availableD (X Dm C W L : M.obj) {i j : Γ → N M} {x : Γ → M.obj}
    (u : Num A i) (v : Num A j) (w : V A x) :
    D A (fun z => Available M X Dm C W L (i z) (j z) (x z)) := by
  apply D.neg
  apply (full M X Dm C).smallBlockD (P:=fun z =>
    (head M X Dm C (j z)).Sec (initial M (i z).v)
      (Eligible M X Dm C W L (i z) (j z)) (x z)) (windowV u v)
  exact (restV (prefixV v.up.up.v) (pasteV (prefixV u.up.up.v) w.up.up (V.last _))).mem
    (eligibleV X Dm C W L u.up.up v.up.up)

def Success (M : Model.{u}) (X Dm C E W L : M.obj) (n m : N M) :=
  Divides.Require (head M X Dm C m) E (initial M n.v) (window n m) (Eligible M X Dm C W L n m)

theorem successD (X Dm C E W L : M.obj) {i j : Γ → N M} {t : Γ → M.obj}
    (u : Num A i) (v : Num A j) (w : V A t) :
    D A (fun z => Success M X Dm C E W L (i z) (j z) (t z)) := by
  apply D.all
  let x := V.last A
  let a := prefixV u.up.v
  apply D.imp (x.mem (partV X a))
  apply D.imp ((qV (V.const _) (V.const _) a x).eq (restV a w.up))
  apply D.imp (availableD _ _ _ _ _ u.up v.up x)
  apply D.ex
  let y := V.last A.up
  let b := prefixV v.up.up.v
  exact (y.mem (partV X b)).and (((qV (V.const X) (V.const E) b y).eq w.up.up).and
    (((restV a.up y).eq x.up).and (y.mem (eligibleV _ _ _ _ _ u.up.up v.up.up))))

def Passes (M : Model.{u}) (X Dm C E W L : M.obj) (h : N M) (t : M.obj) :=
  ∀ n m : N M, h ≤ n → n < m →
    Success M X Dm C E W L n m (rest M (initial M m.v) t)

def TailErgodic (M : Model.{u}) (X Dm E : M.obj) (h : N M) :=
  ∀ i : N M, h ≤ i → FactorErgodic M (read M X i.v) (read M Dm i.v) (read M E i.v)

theorem failure (ad : AD M) (p : CBER M X Dm C R E) (g : GDelta M X Dm W O)
    (l : BoxTable M X Dm O L) (e : TailErgodic M X Dm E h) (a : h ≤ n) (v : n < m) :
    ∃ U, M.sub U (Q M X E (initial M m.v)) ∧
      (∀ t, M.mem t (Q M X E (initial M m.v)) → (M.mem t U ↔ ¬ Success M X Dm C E W L n m t)) ∧
      (piChart M X Dm (initial M m.v)).Borel (fun z => M.mem (q M X E (initial M m.v) z.val) U) ∧
      Meager M X Dm C (initial M m.v) (fun z => M.mem (q M X E (initial M m.v) z) U) ∧
      ∀ x, M.mem x (Part M X (initial M h.v)) →
        Meager M X Dm C (window h m) (fun y => M.mem (q M X E (initial M m.v)
          ((head M X Dm C m).merge (initial M h.v) x y)) U) := by
  have s := split_window p.codes (le_of_lt v)
  have j := s.second.finite_ergodic ad p.family (window_sub n m)
    (fun i hi => e i (ll a ((window_mem n m i).mp hi).1))
  obtain ⟨U,k,t,b,r,o⟩ := s.failure_event (n:=m) ad p (fun _ z => z) j
    (eligible_borel ad p.codes g.borel (l.borel p.codes n m))
  exact ⟨U,k,t,b,r,o _ _ (split_window p.codes (ll a (.inr v))) (prefix_mono a)⟩
end Category
end IU8101.FO

import IU873FiniteMass
/-! Internal effective least selection and the one-jump bitwise limit
argument. Both indices range over the entire omega of the model. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU873.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6500000
set_option maxRecDepth 4800
variable {o : Fn M} {a b c d e f g : Fn M}
variable {Γ : Type u} {A : Ctx M Γ} {i j k t v w : Γ → N M} {x : Γ → Real M}


theorem least_check {P : N M → N M → Prop} (t : Check o (fun i => P (lo i) (hi i)))
    (r : ∀ i, ∃ j, P i j) :
    Computes o (fun i => minim (P i)) ∧
    ∀ i, IU823FO.Machine.Smallest (P i) (minim (P i)) := by
  obtain ⟨f,h,q⟩ := t
  have e (i j) : f (cp i j) = 0 ↔ P i j := by simpa only [lo_cp,hi_cp] using q (cp i j)
  have a (i) : IU823FO.Machine.Smallest (P i) (minim (P i)) :=
    min_spec (fun v => ((((FnV.fixed h.1).call ((Num.const i).cp v))).eq
      (Num.const 0)).congr (fun _ => e i _)) (r i)
  exact ⟨h.search (fun i => ⟨(e _ _).mpr (a i).1,fun j l z => (a i).2 j l ((e _ _).mp z)⟩),a⟩

def Later (f : Fn M) (t j : N M) :=
  hi t ≤ j ∧ f (cp (lo t) j) ≠ f (cp (lo t) (hi t))

theorem later_check (h : Computes o f) :
    Check o (fun i => Later f (lo i) (hi i)) :=
  (Check.le Computes.ident.left.right Computes.ident.right).and
    (Check.ne (Check.eq (h.ap (Computes.ident.left.left.pair Computes.ident.right))
      (h.ap (Computes.ident.left.left.pair Computes.ident.left.right))))

theorem limit_reduction {x y : Real M} (h : Computes (bit x) f)
    (t : ∀ i, ∃ k, ∀ j, k ≤ j → f (cp i j) = bit y i) :
    TLe y (jump x) := by
  obtain ⟨c,d⟩ := jump_test (R:=Later f) (later_check h)
  let P := fun i n => ¬∃ j, n ≤ j ∧ f (cp i j) ≠ f (cp i n)
  have p : Check (bit (jump x)) (fun t => P (lo t) (hi t)) :=
    ((Check.eq ((Computes.self (bitIn (jump x))).ap
      ((Computes.kon c).pair Computes.ident)) (Computes.kon 1)).congr d).neg
  have a (i) : ∃ n, P i n := by
    obtain ⟨k,r⟩ := t i
    exact ⟨k,fun ⟨j,l,u⟩ => u ((r j l).trans (r k (refl _)).symm)⟩
  obtain ⟨m,s⟩ := least_check (P:=P) p a
  apply ((Computes.trans (le_jump x) h).ap (Computes.ident.pair m)).cong
  intro i
  obtain ⟨k,r⟩ := t i
  let n := minim (P i)
  have eq : f (cp i (plus n k)) = f (cp i n) :=
    not_not.mp fun v => (s i).1 ⟨_,leP _ _,v⟩
  exact eq.symm.trans (r _ (leQ _ _))

def Passed (B Y : Real M) (p τ u k n m : N M) :=
  n ≤ m ∧ stretch u m < stretch (totalCount B Y p τ n m) (plus n k)

def startStage (B Y : Real M) (p τ u k n : N M) := minim (Passed B Y p τ u k n)

def Crosses (B Y : Real M) (p τ u k N₀ : N M) :=
  ∀ n, ∃ m, Passed B Y p τ u k (plus N₀ n) m

theorem check_passed (B Y : Real M) (p τ u k : N M)
    (h : Computes (bit (join B Y)) a) (m : Computes (bit (join B Y)) b) :
    Check (bit (join B Y)) (fun i => Passed B Y p τ u k (a i) (b i)) :=
  (Check.le h m).and (Check.lt (comp_scale (Computes.kon _) m)
    (comp_scale (comp_total B Y p τ h m) (h.add (Computes.kon _))))

variable {B Y : Real M} {p τ u k N₀ : N M}
theorem first_crossing (h : Crosses B Y p τ u k N₀) :
    Computes (bit (join B Y)) (fun i => startStage B Y p τ u k (plus N₀ i)) ∧
    ∀ i, IU823FO.Machine.Smallest (Passed B Y p τ u k (plus N₀ i))
      (startStage B Y p τ u k (plus N₀ i)) :=
  least_check (P:=fun i => Passed B Y p τ u k (plus N₀ i))
    (check_passed _ _ _ _ _ _ ((Computes.kon N₀).add Computes.ident.left)
      Computes.ident.right) h

def vote (B Y : Real M) (p τ u k N₀ i n : N M) :=
  let r := plus N₀ n
  let m := startStage B Y p τ u k r
  let y := yesCount B Y p τ r m i
  if totalCount B Y p τ r m < plus y y then (1 : N M) else 0

theorem comp_vote (h : Crosses B Y p τ u k N₀) :
    Computes (bit (join B Y)) (fun t => vote B Y p τ u k N₀ (lo t) (hi t)) := by
  let r : Computes (bit (join B Y)) (fun t => plus N₀ (hi t)) :=
    (Computes.kon _).add Computes.ident.right
  let m := (first_crossing h).1.ap Computes.ident.right
  let y := comp_yes B Y p τ r m Computes.ident.left
  exact (comp_total B Y p τ r m).iflt (y.add y) (Computes.kon 1) (Computes.kon 0)

theorem vote_limit (h : Crosses B Y p τ u k N₀) (s : Real M)
    (e : ∀ i, ∃ m, ∀ n, m ≤ n → vote B Y p τ u k N₀ i n = bit s i) :
    TLe s (jump (join B Y)) :=
  limit_reduction (comp_vote h) (fun i => by
    obtain ⟨m,v⟩ := e i
    exact ⟨m,fun n l => by simpa only [lo_cp,hi_cp] using v n l⟩)

end IU873.Machine

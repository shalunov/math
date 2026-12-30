import FirstJump.SingletonInternal
import FirstJump.SimulationInternal

/-! The family of open cuts S < d and the exterior of the strip can be
coded together, before the high input x is chosen. Positive evidence
for O > d + 1/10 may depend on the representative f. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace FirstJump.RecoveryInternal
universe u
variable {M : Model.{u}}
open Classical Computes IU8114.Finite
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

abbrev Cuts (M : Model.{u}) := N M → Real M → Real M → Prop

def Defined (G : Cuts M) := ∀ {Γ : Type u} {B : Ctx M Γ} {i : Γ → N M} {x w : Γ → Real M},
  Num B i → RV B x → RV B w → D B (fun t => G (i t) (x t) (w t))

def OpenCuts (G : Cuts M) := ∀ i x w, G i x w →
  ∃ n, ∀ y z, Agree x y n → Agree w z n → G i y z

def CutTable (G : Cuts M) (K : Real M) := ∀ i a b,
  Mark K (cp i a) b ↔ ∀ y z, InCyl y a → InCyl z b → G i y z

variable {G : Cuts M} {x f K z : Real M} {P : N M → N M → Prop}

theorem code_cuts (d : Defined G) : ∃ K, CutTable G K := by
  have m : ∃ K : Real M, ∀ i b, Mark K i b ↔
      ∀ y z, InCyl y (hi i) → InCyl z b → G (lo i) y z := by
    apply mark_set
    apply allR
    apply allR
    let a := (RV.view (V.last (base M))).up
    let b := RV.view (V.last (base M).up)
    let w := (Num.norm (V.root M)).up.up
    exact (inCylD a w.lo.hi).imp ((inCylD b w.hi).imp (d w.lo.lo a b))
  obtain ⟨K,h⟩ := m
  exact ⟨K,fun i a b => by rw [h,lo_cp,hi_cp]⟩

def Accepted (K x : Real M) (P : N M → N M → Prop) (i t n w : N M) :=
  P i t ∧ bit K (cp (cp i (Cyl x n)) w) = 1

def stream (K x : Real M) (P : N M → N M → Prop) (j : N M) :=
  let w := lo (hi j)
  let q := hi (hi j)
  if Accepted K x P (lo q) (lo (hi q)) (hi (hi q)) w then cp 1 w else 0

theorem streamPC (u : TLe K x) (p : Check (bit f) (fun j => P (lo j) (hi j))) :
    Computes (bit (join x f)) (stream K x P) := by
  let o := bit (join x f)
  have p' : Check o (fun j => P (lo j) (hi j)) := Computes.trans (join_r x f) p
  have a := p'.pre
    ((ident (o:=o)).right.right.left.pair ident.right.right.right.left)
  simp only [lo_cp,hi_cp] at a
  have c : Computes o (fun j => Cyl x (hi (hi (hi (hi j))))) :=
    Computes.tab (r:=fun _ => bit x) ident.right.right.right.right
      (Computes.ap (join_l _ _) ident.right)
  have v := Check.eq (Computes.ap (u.trans (join_l x f))
    ((ident.right.right.left.pair c).pair ident.right.left)) (kon 1)
  exact (a.both v).choose ((kon 1).pair ident.right.left) (kon 0)

def candidates (G : Cuts M) (x : Real M) (P : N M → N M → Prop) (w : Real M) :=
  ∀ i, (∃ t, P i t) → ¬ G i x w

theorem effectively_closed (d : Defined G) (o : OpenCuts G) :
    ∃ K, ∀ x, TLe K x → ∀ (f : Real M) (P : N M → N M → Prop),
      Check (bit f) (fun j => P (lo j) (hi j)) →
      ∃ a W, Computes (bit (join x f)) a ∧ Enumerates a W ∧
        ∀ w, ¬ OpenAt W 0 w ↔ candidates G x P w := by
  obtain ⟨K,h⟩ := code_cuts d
  refine ⟨K,fun x u f P p => ?_⟩
  have c := streamPC (P:=P) u p
  obtain ⟨W,e⟩ := represents c.1
  refine ⟨_,W,c,e,fun w => ⟨?_,?_⟩⟩
  · rintro b i ⟨t,v⟩ q
    obtain ⟨n,k⟩ := o _ _ _ q
    have m := (h i (Cyl x n) (Cyl w n)).mpr
      (fun y z hy hz => k y z (agreeCyl hy) (agreeCyl hz))
    have z : Accepted K x P i t n (Cyl w n) := ⟨v,bit_one.mpr m⟩
    apply b
    refine ⟨_,(e _ _).mpr ⟨cp (Cyl w n) (cp i (cp t n)),?_⟩,own w n⟩
    simp only [stream,lo_cp,hi_cp,ite_eq_left z]
  rintro a ⟨v,b,q⟩
  obtain ⟨t,r⟩ := (e _ _).mp b
  simp only [stream,hi_cp] at r
  split at r
  · rename_i k
    have m := (h _ _ _).mp (bit_one.mp k.2) x w (own _ _)
    rw [(cp_inj r).2] at m
    exact a _ ⟨_,k.1⟩ (m q)
  exact (tagged_ne _ r).elim

/-- The index i ranges over complete cut codes, including the exterior
of the strip. For separation at w the choice of n precedes q. The
matching relation may depend on z but not on the opposing value w. -/
theorem recover (d : Defined G) (o : OpenCuts G) :
    ∃ K, ∀ x, TLe K x → ∀ (f z : Real M) (P : N M → N M → Prop)
      (matchAt : N M → N M → Prop) (cut : N M → N M → N M),
      Check (bit f) (fun j => P (lo j) (hi j)) →
      (∀ i t, P i t → ¬ G i x z) →
      (∀ n, ∃ q, matchAt n q ∧ ∃ t, P (cut n q) t) →
      (∀ w, w ≠ z → ∃ n, ∀ q, matchAt n q → G (cut n q) x w) →
      TLe x f → TLe (jump x) (join x z) →
      (∀ w, candidates G x P w ↔ w = z) ∧ TLe z (join x f) ∧ TLe (jump x) f := by
  obtain ⟨K,h⟩ := effectively_closed d o
  refine ⟨K,fun x k f z P matchAt cut chk upper hit separate dom complete => ?_⟩
  have single (w) : candidates G x P w ↔ w = z := by
    constructor
    · intro p
      apply Classical.byContradiction; intro ne
      obtain ⟨n,r⟩ := separate w ne
      obtain ⟨q,m,b⟩ := hit n
      exact p _ b (r q m)
    rintro rfl i ⟨t,p⟩
    exact upper _ _ p
  obtain ⟨a,W,u,e,v⟩ := h x k f P chk
  have q := fun w => (v w).trans (single w)
  exact ⟨single,compute_open u e q,jump_of_open u e q dom complete⟩

end FirstJump.RecoveryInternal

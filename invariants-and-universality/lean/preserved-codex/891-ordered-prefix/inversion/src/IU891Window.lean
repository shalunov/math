import IU881Slots

/-! Ordered matching, §8.9.1. A concrete test on the original internal tapes.
A window at p uses the p+1 bits strictly after p. For a fixed tape, agreement
at arbitrarily late windows defines a dense G-delta null set. This file codes
its open covers in the model and assigns a canonical window to a hit. -/
open IU16410 IU823FO IU823FO.Machine IU881 Classical
noncomputable section
namespace IU891
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

def window (p j : N M) := plus (S p) j

def Same (x y : Real M) (p : N M) :=
  ∀ j, j ≤ p → (M.mem (window p j).v x.v ↔ M.mem (window p j).v y.v)

def Often (x y : Real M) := ∀ k, ∃ p, k ≤ p ∧ Same x y p

theorem oftenD {r s : Γ → Real M} (h : RV A r) (g : RV A s) :
    D A (fun a => Often (r a) (s a)) := by
  unfold Often Same window
  fd
  · exact h.up.up.up.v
  · exact g.up.up.up.v

theorem window_late (p j : N M) : p < window p j :=
  tll (next p) (leP _ _)

theorem window_mono (p : N M) {j l : N M} (h : j ≤ l) :
    window p j ≤ window p l := monoR _ h

def place (b p j : N M) := cp b (window p j)

theorem place_late (b p j : N M) : p < place b p j :=
  tll (window_late p j) (cpR _ _)

theorem place_mono (b p : N M) {j l : N M} (h : j ≤ l) :
    place b p j ≤ place b p l := Slots.slot_mono h

theorem place_inj {b p j l : N M} (h : place b p j = place b p l) : j = l :=
  cancel (cp_inj h).2

def Fits (t : Real M) (b k n p : N M) (w : M.obj) :=
  k ≤ p ∧ place b p p < n ∧
    ∀ j, j ≤ p → (M.mem (place b p j).v w ↔ M.mem (window p j).v t.v)

theorem fitsD {i j : Γ → N M} {f : Γ → M.obj} (t : Real M) (b k : N M)
    (u : Num A i) (v : Num A j) (s : V A f) :
    D A (fun a => Fits t b k (i a) (j a) (f a)) := by
  unfold Fits place window
  fd

def opens (t : Real M) (b k : N M) :=
  IU881.cut M (cross M M.omega (M.power M.omega)) fun u =>
    ∃ (n p : N M) (w : M.obj), u = M.ordered n.v w ∧ Fits t b k n p w

variable {t : Real M} {b k n p m : N M} {x : M.obj}

theorem in_opens (t : Real M) (b k n : N M) (x : M.obj) (sx : M.sub x n.v) :
    M.mem (M.ordered n.v x) (opens t b k) ↔ ∃ p, Fits t b k n p x := by
  unfold opens
  rw [mem_cut _ (by repeat' first | with_reducible apply fitsD | fo2)]
  constructor
  · rintro ⟨_,i,p,w,e,h⟩
    obtain ⟨a,rfl⟩ := op_inj (M:=M) e
    obtain rfl := N.ext a
    exact ⟨p,h⟩
  · rintro ⟨p,h⟩
    exact ⟨in_cross n.ok ((M.power_spec _ _).mpr (fun _ hx => Slots.nat_sub _ _ (sx _ hx))),
      n,p,x,rfl,h⟩

theorem covered (z : Real M) (h : Often (row M z b) t) (k : N M) :
    ∃ n, hit M (opens t b k) z.v n := by
  obtain ⟨p,hp,e⟩ := h k
  let n := S (place b p p)
  let w := IU881.cut M n.v (fun i => M.mem i z.v)
  have hw (i) : M.mem i w ↔ M.mem i n.v ∧ M.mem i z.v := mem_cut _ (by fo) _
  have sub : M.sub w n.v := fun _ hi => ((hw _).mp hi).1
  refine ⟨n,w,(in_opens _ _ _ _ _ sub).mpr ⟨p,hp,next _,fun j hj => ?_⟩,
    sub,fun i hi => by rw [hw,and_iff_right hi]⟩
  have a : M.mem (place b p j).v n.v := ltS.mpr (place_mono _ _ hj)
  rw [hw,and_iff_right a]
  exact (row_spec z b _).symm.trans (e j hj)

theorem fits_seen (h : seen M (opens t b k) x n) : ∃ p, Fits t b k n p x := by
  obtain ⟨_,l,hl,w,hw,sub,agree⟩ := h
  obtain ⟨p,hp,bound,u⟩ := (in_opens _ _ _ _ _ sub).mp hw
  refine ⟨p,hp,tll bound hl,fun j hj => ?_⟩
  exact (agree _ (llt (place_mono _ _ hj) bound)).trans (u j hj)

def firstHit (t : Real M) (b k n : N M) (x : M.obj) :=
  pick 0 (Smallest (fun p => Fits t b k n p x))

theorem first_spec (h : seen M (opens t b k) x n) :
    Fits t b k n (firstHit t b k n x) x := by
  obtain ⟨p,hp⟩ := least (P:=fun r => Fits t b k n r x)
    (fitsD _ _ _ (Num.const _) (Num.norm (V.root _)) (V.const _)) (fits_seen h)
  rw [firstHit,pick_spec hp (fun _ g => g.eq hp)]
  exact hp.1

theorem firstV {f : Γ → M.obj} (t : Real M) (b k n : N M) (u : V A f) :
    Num A fun a => firstHit t b k n (f a) := by
  unfold firstHit Smallest
  apply Num.pick
  repeat' first | with_reducible apply fitsD | fo2

end IU891

import IU881Choice
/-! Explicit open covers of any internally listed sequence on one
row. A finite matching prefix gives k free data positions and a unary
index. Recode into the remaining m positions at level k+m. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i : Γ → N M}

namespace Slots
open IU823FO.Machine
variable {k n m e l b : N M} {L x y : M.obj}

theorem nat_sub (n : N M) : M.sub n.v M.omega := by
  apply D.ind (r:=fun n => M.sub n.v M.omega) _ _ _ n
  · sets881
  · exact fun _ h => (M.empty_spec _ h).elim
  · intro i h t ht
    rcases (tag_mem (M:=M)).mp ht with p|rfl
    · exact h _ p
    · exact i.ok

theorem nat_covered {w : M.obj} (u : M.sub w n.v) {i} (hi : M.mem i w) :
    ∃ j : N M, i = j.v ∧ j < n :=
  ⟨⟨_,nat_sub n _ (u _ hi)⟩,rfl,u _ hi⟩

def slot (b k j : N M) := cp b (plus k j)

theorem slot_inj {j r : N M} (h : slot b k j = slot b k r) : j = r :=
  cancel (cp_inj h).2

theorem slot_mono {j r : N M} (h : j ≤ r) : slot b k j ≤ slot b k r := by
  rcases h with rfl|l
  · exact refl _
  · exact le_of_lt (cp_lt (strictR _ (strictR _ l)))

theorem slot_high (b k j : N M) : k ≤ slot b k j := ll (leP _ _) (cpR _ _)

def matched (M : Model.{u}) (L : M.obj) (b k n e : N M) (w : M.obj) :=
  slot b k (plus k e) < n ∧
  ∀ j, j ≤ plus k e →
    (M.mem (slot b k j).v w ↔ M.mem (plus k j).v (read M L e.v))

theorem matchedD {j : Γ → N M} (L : M.obj) (b k : N M)
    (a : Num A i) (c : Num A j) (d : V A f) :
    D A (fun t => matched M L b k (i t) (j t) (f t)) := by
  unfold matched slot; fd

/-- Cylinder code, without using the ambient topology. -/
def cover (M : Model.{u}) (L : M.obj) (b k : N M) :=
  cut M (cross M M.omega (M.power M.omega)) fun t =>
    ∃ (n e : N M) (w : M.obj), t = M.ordered n.v w ∧ matched M L b k n e w

theorem cover_mem (L : M.obj) (b k n : N M) (w : M.obj) (hw : M.sub w n.v) :
    M.mem (M.ordered n.v w) (cover M L b k) ↔ ∃ e, matched M L b k n e w := by
  unfold cover
  rw [mem_cut _ (by repeat' first | with_reducible apply matchedD | fo2)]
  constructor
  · rintro ⟨_,i,t,y,h,r⟩
    obtain ⟨u,rfl⟩ := op_inj (M:=M) h
    obtain rfl := N.ext u
    exact ⟨_,r⟩
  · rintro ⟨e,h⟩
    exact ⟨in_cross n.ok ((M.power_spec _ _).mpr (fun _ hx => nat_sub _ _ (hw _ hx))),
      n,e,w,rfl,h⟩

theorem cover_hits (k : N M) (z : Real M) (e : N M)
    (h : read M L e.v = (row M z b).v) : ∃ n, hit M (cover M L b k) z.v n := by
  let n := S (slot b k (plus k e))
  let w := cut M n.v (fun i => M.mem i z.v)
  have hw (i) : M.mem i w ↔ M.mem i n.v ∧ M.mem i z.v := mem_cut _ (by fo) _
  have sub : M.sub w n.v := fun _ hi => ((hw _).mp hi).1
  refine ⟨n,w,(cover_mem _ _ _ _ _ sub).mpr ⟨e,next _,fun j hj => ?_⟩,
    sub,fun i hi => by rw [hw,and_iff_right hi]⟩
  have hi : M.mem (slot b k j).v n.v := ltS.mpr (slot_mono hj)
  rw [hw,and_iff_right hi,h,row_spec]
  rfl

theorem seen_match (h : seen M (cover M L b k) x n) :
    ∃ e, matched M L b k n e x := by
  obtain ⟨_,i,hi,s,hs,sub,agree⟩ := h
  obtain ⟨e,hlt,he⟩ := (cover_mem _ _ _ _ _ sub).mp hs
  refine ⟨e,tll hlt hi,fun j hj => ?_⟩
  exact (agree _ (llt (slot_mono hj) hlt)).trans (he _ hj)

def witnessAt (M : Model.{u}) (L : M.obj) (b k n : N M) (w : M.obj) :=
  pick 0 (Smallest (fun e => matched M L b k n e w))

theorem witness_spec (h : seen M (cover M L b k) x n) :
    matched M L b k n (witnessAt M L b k n x) x := by
  obtain ⟨e,he⟩ := least (P:=fun t => matched M L b k n t x)
    (matchedD _ _ _ (Num.const _) (Num.norm (V.root _)) (V.const _)) (seen_match h)
  rw [witnessAt,pick_spec he (fun _ g => g.eq he)]
  exact he.1

theorem witnessV (L : M.obj) (b k n : N M) (u : V A f) :
    Num A fun a => witnessAt M L b k n (f a) := by
  unfold witnessAt Smallest
  apply Num.pick
  repeat' first | with_reducible apply matchedD | fo2
end Slots
end IU881

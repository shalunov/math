import IU222LiftedEvents
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Directions
open IU863.Labels.Walsh (toggleBit toggled toggleD)
set_option maxHeartbeats 8000000
variable {d n i j p q k b : N M} {s t r u v w x C E : Real M} {G : M.obj}
    {R : Real M → Real M → Prop} {F : Real M → N M → N M → Prop}


variable {T U V₀ : N M → Real M → N M}

def slotCode (r : Real M) := minim (fun i => bit r (S (ev i)) = 0)
theorem slotCodeD {r : Γ → Real M} (a : RV A r) : Num A (fun t => slotCode (r t)) := by
  apply minD
  let i := Num.norm (V.last A)
  exact (bitD a.up (i.add i).s).eq (Num.const _)

theorem slot_eq (r : Real M) (i t : N M) : slotCode (record r i t) = t := by
  let s := record r i t
  let P := fun j => bit s (S (ev j)) = 0
  have h (j) : P j ↔ t ≤ j := by
    unfold P s record ev
    rw [(join_spec _ _ j).2,tag_bit]
    rcases split_lt j t with e|e
    · rw [ite_eq_left e]
      exact ⟨fun a => (nz a).elim,fun b => (nlt b e).elim⟩
    rw [ite_eq_right (nlt e)]
    exact ⟨fun _ => e,fun _ => rfl⟩
  have j := (h t).mpr (refl _)
  have u := min_spec (P:=P)
    (fun i => (bitD (RV.const _) (i.add i).s).eq (Num.const _)) ⟨t,j⟩
  exact anti ((split_lt _ _).resolve_left (fun e => u.2 _ e j)) ((h _).mp u.1)

theorem read_slots (G : M.obj) (T U V₀ : N M → Real M → N M) (i : N M) (r : Real M) :
    let c := slotCode (received G (slots T U V₀) i r)
    lo c = T i r ∧ lo (hi c) = U i r ∧ hi (hi c) = V₀ i r := by
  simp only [received,slot_eq,slots,lo_cp,hi_cp,and_self]

structure Labeling (G : M.obj) (E : Real M) (n b d : N M)
    (T : N M → Real M → N M) : Prop where
  fixed : FixedIndex G E n b d T
  actions : AE M (SignedStable G n b d T)
  cover : ∃ k, 0 < k ∧ k ≤ n ∧ AE M (fun r => HitsAll T n k r ∧ ∀ i, i < n → T i r < k)
  classifies : ∀ F Q, AlmostFixed G n b d F Q → ∃ H, LocalPred M H ∧
    AE M (fun r => ∀ i, i < n → ∀ s, Nonzero d s → (F r i (Cyl s d) ↔ H (T i r)))

theorem labeling (ad : AD M) (o : Obstruction x n G C E) (b : N M)
    (v : 0 < d) (l : pow (S n) < pow d) :
    ∃ T, Labeling G E n b d T := by
  obtain ⟨k,t,g⟩ := components ad o b l
  exact ⟨t,g.stable,signed_stable ad o g.stable,⟨k,g.positive,g.bound,g.full⟩,
    fun _ _ => decide_ae ad o g v⟩

theorem larger (h : pow (S n) < pow d) : pow (S n) < pow (twice d) := by
  apply tll h
  unfold twice pow
  rw [stretch_assoc]
  have l := stretch_mono d (Sle.mpr (pow_pos d) : (1 : N M) ≤ pow d)
  exact l

end Directions
end IU222FO.Decode

import RR.ModelCoefficientScore
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Energy
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart Radius Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
variable {P Q : N M → Prop} {a b c d x y z w k n h t : N M} {f g : Fn M}
variable {C U : N M → N M → Prop} {m j₀ l r : N M}

open Joint

def MeshPoint (U : N M → N M → Prop) (d h r k : N M) :=
  (k = 0 ∨ stretch k (plus d h) < stretch (gridSize U (pow d)) r) ∧
    stretch (gridSize U (pow d)) r ≤ stretch (S k) (plus d h)

/-- Take the last strict point, with the zero mesh as fallback. -/
theorem choose_mesh (v : SeqDef M U) (s : ∀ i w, U i w → Level h w) (d r : N M) :
    ∃ k, k < pow r ∧ MeshPoint U d h r k := by
  let P := fun k => k = 0 ∨ stretch k (plus d h) < stretch (gridSize U (pow d)) r
  have t : LocalPred M P := fun k => (k.eq (Num.const _)).or
    ((stretchD k (Num.const _)).lt (Num.const _))
  have y (k) (b : P k) : k < pow r := by
    rcases b with rfl|e
    · exact pow_pos _
    have z := tll e (stretch_mono r (grid_cap v s (pow d)))
    rw [pow,← stretch_assoc 1 d h,stretch_swap 1] at z
    exact (split_lt _ _).resolve_right (fun a => nlt (stretch_mono _ a) z)
  obtain ⟨k,u,f⟩ := max_index t (.inl rfl) ⟨pow r,y⟩
  exact ⟨k,y _ u,u,(total _ _).resolve_right (fun e => f (.inr e))⟩

theorem difference (v : SeqDef M U) (s : ∀ i w, U i w → Level h w)
    (c : SeqDef M C) (sub : ∀ i w, C i w → U i w) (n : N M) :
    gridSize U n = plus (gridSize C n) (gridSize (no U C) n) := by
  apply Card.value
  apply (counted (SeqDef.row (pairsD c) n) (pairs_bound (n:=h)
    (fun i w e => s _ _ (sub i w e)) n)).add
    (counted (SeqDef.row (pairsD (noD v c)) n) (pairs_bound (n:=h)
      (fun i w e => s _ _ e.1) n))
  · rintro _ ⟨i,w,rfl,_,a⟩ ⟨j,z,e,_,_,b⟩
    obtain ⟨rfl,rfl⟩ := cp_inj e
    exact b a
  intro z
  constructor
  · rintro ⟨i,w,rfl,t,u⟩
    by_cases b : C i w
    · exact .inl ⟨_,_,rfl,t,b⟩
    exact .inr ⟨_,_,rfl,t,u,b⟩
  rintro (⟨i,w,rfl,t,b⟩|⟨i,w,rfl,t,b,_⟩)
  · exact ⟨_,_,rfl,t,sub _ _ b⟩
  exact ⟨_,_,rfl,t,b⟩

theorem mesh_error (v : SeqDef M U) (s : ∀ i w, U i w → Level h w)
    (u : MeshPoint U d h r k) (c : SeqDef M C) (sub : ∀ i w, C i w → U i w)
    (l : stretch k (plus d h) ≤ stretch (gridSize C (pow d)) r) :
    stretch (gridSize (no U C) (pow d)) r ≤ stretch (pow d) h := by
  have b := u.2
  rw [difference v s c sub,stretch_add,Representation.stretch_one_more] at b
  rw [pow,← stretch_assoc]
  exact drop_add (ll (monoL _ l) b)

end RR.Internal.Energy

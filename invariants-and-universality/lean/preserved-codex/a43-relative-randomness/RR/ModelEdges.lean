import RR.ModelDyadicOp
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Representation
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {R : Real M} {a : Frame M} {T : Tower a} {i j k n p q : N M}

def Edge (T : Tower a) (R : Real M) (n i k t : N M) :=
  Hits (indexed (T.level n)) R (edgeKey i k t)

theorem edgeD {Γ : Type u} {A : Ctx M Γ} {n i k t : Γ → N M}
    (x : Num A n) (y : Num A i) (z : Num A k) (s : Num A t) :
    D A (fun w => Edge T R (n w) (i w) (k w) (t w)) :=
  ((bitD (indexedD ((FnV.fixed T.computes.1).call x) (RV.const R))
    ((y.cp z).cp s)).eq (Num.const 1)).congr fun _ => listed _ _ _

theorem children (T : Tower a) (R : Real M) (n i k : N M) :
    (Edge T R (S n) i (ev k) 0 ↔ mid a R (T.level n) i k 0) ∧
    (Edge T R (S n) i (ev k) 1 ↔ Edge T R n i k 1) ∧
    (Edge T R (S n) i (S (ev k)) 0 ↔ Edge T R n i k 0) ∧
    (Edge T R (S n) i (S (ev k)) 1 ↔ mid a R (T.level n) i k 1) := by
  simp only [Edge,T.step]
  exact child_specs _ _ _ _ _

theorem edge_cover (u : Good a R) (T : Tower a) (n i k : N M) :
    Edge T R n i k 0 ∨ Edge T R n i k 1 := by
  apply D.ind (r:=fun n => ∀ k, Edge T R n i k 0 ∨ Edge T R n i k 1) _ _ _ n k
  · apply D.allN
    let j := Num.norm (V.last (base M))
    let m := (Num.norm (V.root M)).up
    exact (edgeD m (Num.const _) j (Num.const _)).or (edgeD m (Num.const _) j (Num.const _))
  · intro k
    rw [Edge,Edge,T.initial,T.initial,start_upper,start_lower,← input_iff]
    exact Classical.or_iff_not_imp_left.mpr ((u (input M) (lo i)).2 _).2
  intro n ih k
  obtain ⟨j,b⟩ := parity k
  have x := inserted u (switched M) (cp (T.level n) (cp i j))
    (by rw [switched_iff,switched_iff]; exact ih j)
  have c := children T R n i j
  rcases b with rfl|rfl
  · rw [c.1,c.2.1,Edge,← switched_iff]
    exact x.2.1
  rw [c.2.2.1,c.2.2.2,Edge,← switched_iff]
  exact x.2.2

def Child (k p : N M) := k = ev p ∨ k = S (ev p)

theorem child_bounds (b : Child k p) : ev p ≤ k ∧ k ≤ S (ev p) := by
  rcases b with rfl|rfl
  · exact ⟨refl _, .inr (next _)⟩
  exact ⟨.inr (next _),refl _⟩

theorem edge_parent (u : Good a R) (b : Child k p) :
    (Edge T R (S n) i k 0 → Edge T R n i p 0) ∧
    (Edge T R (S n) i k 1 → Edge T R n i p 1) := by
  let j := cp (T.level n) (cp i p)
  have c := children T R n i p
  have h := mid_spec a (switched M) R j
  rcases b with rfl|rfl
  · rw [c.1,c.2.1]
    refine ⟨fun w => ?_,id⟩
    obtain ⟨m,_,t⟩ := h.1.mp w
    exact (switched_iff _ _ _ _ _).mp ((u (switched M) (cp j 0)).1.mpr ⟨m,t⟩)
  rw [c.2.2.1,c.2.2.2]
  refine ⟨id,fun w => ?_⟩
  obtain ⟨m,_,t⟩ := h.2.mp w
  exact (switched_iff _ _ _ _ _).mp ((u (switched M) (cp j 1)).1.mpr ⟨m,t⟩)

end RR.Internal.Representation

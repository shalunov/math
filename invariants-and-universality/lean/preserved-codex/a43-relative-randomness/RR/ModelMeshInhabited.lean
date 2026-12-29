import RR.ModelCodedLaw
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

theorem bounded_code (p : LocalPred M P) (s : Bounded P) :
    ∃ t, ∀ w, Mask t w ↔ P w := by
  obtain ⟨m,b⟩ := s
  let f := fun w => if P w then (1:N M) else 0
  have g : Inside f := graph_exists (Num.cond (p (Num.norm (V.root _)))
    (Num.const _) (Num.const _))
  refine ⟨tab m f,fun w => ?_⟩
  rw [Mask,lo_tab]
  by_cases l : w < m
  · rw [look_tab g l]
    by_cases h : P w <;> simp [l,h,f,nz]
  exact iff_of_false (fun e => l e.1) (fun e => l (b _ e))

theorem answer_exists (v : SeqDef M U) (s : ∀ i w, U i w → Level h w)
    (m₀ : MeshPoint U d h r k) : ∃ z, Answer U (sectionAt z) d h r k := by
  obtain ⟨z,e⟩ := bounded_code (SeqDef.row (pairsD v) (pow d)) (pairs_bound s _)
  have p (i w) : sectionAt z i w ↔ i < pow d ∧ U i w := by
    rw [sectionAt,e]
    constructor
    · rintro ⟨a,b,y,l,u⟩
      obtain ⟨rfl,rfl⟩ := cp_inj y
      exact ⟨l,u⟩
    exact fun t => ⟨_,_,rfl,t⟩
  have t : Pairs (sectionAt z) (pow d) = Pairs U (pow d) := by
    funext w
    apply propext
    constructor
    · rintro ⟨i,u,rfl,b,a⟩
      exact ⟨i,u,rfl,b,((p i u).mp a).2⟩
    rintro ⟨i,u,rfl,b,a⟩
    exact ⟨i,u,rfl,b,(p _ _).mpr ⟨b,a⟩⟩
  refine ⟨z,sectionD _,fun i w u => ((p i w).mp u).2,?_⟩
  have y : gridSize (sectionAt z) (pow d) = gridSize U (pow d) := congrArg count t
  rw [y]
  rcases m₀.1 with rfl|l
  · rw [zero_stretch]
    exact zle _
  exact .inr l

theorem responses_exist (v : SeqDef M U) (s : ∀ i w, U i w → Level h w)
    (m₀ : MeshPoint U d h r k) : ∃ w, Responses U d h r k w := by
  obtain ⟨z,e⟩ := answer_exists v s m₀
  let w := tab 1 (fun _ => cp z 1)
  have len : lo w = 1 := lo_tab _ _
  have u (i) (p : i < lo w) : look w i = cp z 1 := by
    rw [len] at p
    exact look_tab (const_in _) p
  refine ⟨w,?_,fun i p => ?_⟩
  · have l : 0 < lo w := by rw [len]; exact next _
    have b := one_term (weights_in w) l
    rw [weights,u _ l,hi_cp] at b
    exact tll (next _) b
  rw [entries,u _ p,lo_cp]
  exact e

end RR.Internal.Energy

import IU884InternalColumns

/-! View the address graph as a bijection onto just its used positions.
    Lift the resulting relative open set to the full tape. -/

open InvariantsUniversality.Internal884
open InvariantsUniversality.Internal884.ZF
open InvariantsUniversality.Internal884.Column
noncomputable section

namespace IU891.Cover

universe u
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4500

variable {X : Type u} [lang.Structure X] [ZF X]
variable {A B C R T D f g U V W n v x y z : X}

/-- Keep the graph itself so that all subsequent pullbacks read its
    original edges. The image need not exhaust the target. -/
theorem bijective_on_image (hf : Injection f C B) :
    ∃ A, Sub A B ∧ Bijection f C A := by
  obtain ⟨A,s,h⟩ := hf.image (sub_self C)
  refine ⟨A,s,⟨?_,hf.1.2.1,hf.1.2.2⟩,hf.2,?_⟩
  · intro p hp
    obtain ⟨i,j,hi,_,e⟩ := hf.1.1 p hp
    exact ⟨i,j,hi,(h j).mpr ⟨_,hi,p,hp,e⟩,e⟩
  · intro j hj
    obtain ⟨i,_,he⟩ := (h j).mp hj
    exact ⟨i,he⟩

/-- A set of tapes whose restriction to the used positions lies in V. -/
def Lifted (A V W : X) :=
  Sub W (power (ωₘ : X)) ∧ ∀ y, Tape y → (y ∈ₘ W ↔ cap y A ∈ₘ V)

theorem lift_exists (A V : X) : ∃ W, Lifted A V W := by
  obtain ⟨W,h,k⟩ := sep (power (ωₘ : X)) (fun y => ∃ x, x ∈ₘ V ∧ Restricts y A x)
    (by iu884_formula)
  refine ⟨W,h,fun y hy => (k y (power_spec.mpr hy)).trans ?_⟩
  constructor
  · rintro ⟨x,hx,hc⟩
    have d : x = cap y A := ZF.ext fun i => (hc i).trans (mem_cap y A i).symm
    exact d ▸ hx
  · exact fun hx => ⟨_,hx,mem_cap y A⟩

theorem cap_sub (y A : X) : Sub (cap y A) A :=
  fun i hi => ((mem_cap y A i).mp hi).2

theorem lift_open (s : Tape A) (h : OpenBits A V) (e : Lifted A V W) :
    PrefixOpen W := by
  refine ⟨e.1,?_⟩
  intro y hy
  have k := (e.2 y (power_spec.mp (e.1 _ hy))).mp hy
  obtain ⟨B,r,hb,fin,hr,w⟩ := h.2 _ k
  obtain ⟨n,hn,bd⟩ := bounded_bits fin (sub_trans hb s)
  refine ⟨n,hn,?_⟩
  intro z hz ag
  apply (e.2 z hz).mpr
  refine w _ (cap_sub _ _) ?_
  intro i
  rw [hr,mem_cap,mem_cap]
  exact and_congr_left fun hi => and_congr_left fun _ => ag i (bd i hi)

theorem cap_pull (b : Bijection f C A) (h : Pull f y x) :
    Pull f (cap y A) x := by
  intro i
  rw [h]
  apply exists_congr
  intro j
  exact and_congr_right fun hj => ((mem_cap y A j).trans
    (and_iff_left (b.1.val hj).2)).symm

/-- Reindex the physical cover using the actual address graph, preserving
    its rational comparison on the image. -/
theorem image_cover (b : Bijection f C A) (o : OpenBits C U)
    (q : OpenBound C U (num 1) v) :
    ∃ V, OpenBits A V ∧ OpenBound A V (num 1) v ∧
      ∀ x y, Sub x C → Pull f y x → x ∈ₘ U → cap y A ∈ₘ V := by
  obtain ⟨V,p,t⟩ := b.transport_open o
  exact ⟨V,p,b.transport_bound t q,fun x y hx hy =>
    (t.2 x _ hx (cap_sub y A) (cap_pull b hy)).mp⟩

end IU891.Cover

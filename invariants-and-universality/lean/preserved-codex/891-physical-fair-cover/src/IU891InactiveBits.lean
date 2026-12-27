import IU891CoverImage

/-! Reattach the unused bits of a prefix before comparing cardinalities. -/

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

/-- A physical completion x and one inactive word t suffice. No family of
    completions is selected. The tape agrees with x throughout A and has
    the prescribed entire word w below n. -/
theorem fill (s : Tape A) (hn : n ∈ₘ ωₘ) (r : Rest (cap A n) n R)
    {b t w : X} (a : Sub x A) (d : Restricts x (cap A n) b)
    (ht : Sub t R) (k : Cup b t w) :
    ∃ y, Tape y ∧ cap y A = x ∧ Restricts y n w := by
  obtain ⟨y,hy,e⟩ := sep ωₘ (fun i => i ∈ₘ x ∨ i ∈ₘ t) (by iu884_formula)
  have in_t (i : X) (hi : i ∈ₘ t) : i ∈ₘ n ∧ ¬ i ∈ₘ A := by
    obtain ⟨u,v⟩ := (r _).mp (ht i hi)
    exact ⟨u,fun q => v ((mem_cap _ _ _).mpr ⟨q,u⟩)⟩
  have u : Cup x t y := by
    intro i
    refine ⟨fun h => (e i (hy i h)).mp h,fun h => (e i ?_).mpr h⟩
    exact h.elim (fun hx => s i (a i hx)) (fun j => nat_sub _ hn i (in_t i j).1)
  refine ⟨y,hy,ZF.ext ?_,?_⟩
  · intro i
    rw [mem_cap,u]
    exact ⟨fun h => h.1.resolve_right (fun j => (in_t i j).2 h.2),
      fun h => ⟨.inl h,a i h⟩⟩
  · intro i
    rw [k,d,mem_cap,u]
    constructor
    · rintro (⟨hx,_,hi⟩|ht')
      · exact ⟨.inl hx,hi⟩
      · exact ⟨.inr ht',(in_t i ht').1⟩
    · rintro ⟨hx|ht',hi⟩
      · exact .inl ⟨hx,a i hx,hi⟩
      · exact .inr ht'

/-- Traces T of the accepted level D on B, computed using the inverse
    word chart. Their cylinders in A lie in V. Each accepted word is
    retained with its entire inactive part in the embedding. -/
theorem trace_bound (s : Tape A) (e : Lifted A V W) (hn : n ∈ₘ ωₘ)
    (d : Sub D (power n)) (c : CylinderIn ωₘ n D W)
    (r : Rest (cap A n) n R)
    (b : Bijection g (prod (power (cap A n)) (power R)) (power n))
    (u : ∀ x y, edge g x y → UnionWord x y) :
    ∃ T, Sub T (power (cap A n)) ∧ CylinderIn A (cap A n) T V ∧
      Embeds D (prod T (power R)) := by
  obtain ⟨Y,hY,im,_⟩ := b.preimage d
  obtain ⟨_,chart⟩ := b.inj.restrict hY im
  obtain ⟨T,hT,h⟩ := sep (power (cap A n))
    (fun i => ∃ j p, IsOP i j p ∧ p ∈ₘ Y) (by iu884_formula)
  refine ⟨T,hT,?_,chart.emb_rev.trans (sub_emb ?_)⟩
  · rintro x hx ⟨a,ha,dx⟩
    obtain ⟨t,p,hp,hy⟩ := (h a (hT a ha)).mp ha
    rw [op_spec.mp hp] at hy
    have ht := power_spec.mp (op_mem.mp (hY _ hy)).2
    obtain ⟨w,gw⟩ := b.1.2.1 _ (hY _ hy)
    have hw := (im w).mpr ⟨_,hy,gw⟩
    obtain ⟨_,_,o,k⟩ := u _ _ gw
    obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp o)
    obtain ⟨y,ty,q,dy⟩ := fill s hn r hx dx ht k
    exact q ▸ (e.2 y ty).mp (c y ty ⟨_,hw,dy⟩)
  · intro p hp
    obtain ⟨a,t,ha,ht,rfl⟩ := prod_elim (hY p hp)
    exact op_mem.mpr ⟨(h _ ha).mpr ⟨_,_,op_spec.mpr rfl,hp⟩,ht⟩

/-- The numerator of the original bound is one. The denominator v
    multiplies the entire set of level words, not just their traces. -/
theorem level_cost (s : Tape A) (e : Lifted A V W)
    (q : OpenBound A V (num 1) v) (hn : n ∈ₘ ωₘ)
    (d : Sub D (power n)) (c : CylinderIn ωₘ n D W) :
    Embeds (prod v D) (power n) := by
  obtain ⟨R,r⟩ := separation n (fun i => ¬i ∈ₘ cap A n) (by
    let B := cap A n
    change FO (fun f : Unit → X => ¬ f () ∈ₘ B)
    iu884_formula)
  have sn := cap_sub A n
  obtain ⟨g,b,u⟩ := word_product sn r
  obtain ⟨T,hT,t,m⟩ := trace_bound s e hn d c r b u
  have sa : Sub (cap A n) A := fun i hi => ((mem_cap _ _ _).mp hi).1
  have fin := finite_iff.mp (k_subset (k_nat _ hn) sn)
  have cost := (q _ _ sa fin hT t).trans (unit_left _)
  obtain ⟨_,a⟩ := reassoc v T (power R)
  exact ((self_emb v).mul m).trans (a.emb_rev.trans
    ((cost.mul (self_emb _)).trans b.emb))

end IU891.Cover

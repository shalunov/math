import FirstJump.Transfer.Internal.Interpolate

/-! Partial search in the book's actual numerical evaluator, including nonstandard certificates. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal.Cubical
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {a b f x : Fn M} {z r y U V : Real M} {i j k m n w : N M}

open IU8114.Finite

theorem search_partial {P : N M → N M → Prop}
    (d : Check (bit y) (fun t => P (lo t) (hi t))) :
    ∃ e, ∀ i j, Out y e i j ↔ Machine.Smallest (P i) j := by
  obtain ⟨e,h⟩ := compile d
  refine ⟨Finite.search e,fun i j => ⟨?_,?_⟩⟩
  · rintro ⟨t,v,r⟩
    obtain ⟨z,g⟩ := (rule_search _ _ _ _ _).mp (v _ _ _ r)
    have q := h.read v z
    simp only [lo_cp,hi_cp,zero_test] at q
    refine ⟨q,fun n l u => ?_⟩
    obtain ⟨_,w,a⟩ := g _ l
    exact a ((h.read v w).symm.trans (by simp only [lo_cp,hi_cp,zero_test,u]))
  intro t
  obtain ⟨s,v,r⟩ := search_rows h (S j) i
  apply insert v
  apply (rule_search _ _ _ _ _).mpr
  obtain ⟨c,w⟩ := r j (next _)
  have z : c = 0 := (h.read v w).symm.trans (by simp only [lo_cp,hi_cp,zero_test,t.1])
  refine ⟨z ▸ w,fun n l => ?_⟩
  obtain ⟨a,g⟩ := r _ (IU823FO.trans l (next _))
  refine ⟨a,g,fun r => t.2 n l ?_⟩
  have q := (h.read v g).trans r
  simpa only [lo_cp,hi_cp,zero_test] using q

theorem query_partial {P : N M → N M → Prop} {ans : N M → N M → N M}
    (d : Check (bit y) (fun t => P (lo t) (hi t)))
    (c : Computes (bit y) (fun t => ans (lo t) (hi t))) :
    ∃ e, ∀ i v, Out y e i v ↔ ∃ j, Machine.Smallest (P i) j ∧ ans i j = v := by
  obtain ⟨e,l⟩ := search_partial (P:=P) d
  obtain ⟨a,h⟩ := compile c
  refine ⟨comp a (Finite.pair (arg M) e),fun i w => ⟨?_,?_⟩⟩
  · rintro ⟨t,v,r⟩
    obtain ⟨n,z,q⟩ := (rule_comp _ _ _ _ _ _).mp (v _ _ _ r)
    obtain ⟨p,b,j,o,rfl⟩ := (rule_pair _ _ _ _ _ _).mp (v _ _ _ z)
    have t := h.read v q
    rw [lo_cp,hi_cp,(rule_arg _ _ _ _).mp (v _ _ _ b)] at t
    exact ⟨j,(l _ _).mp ⟨_,v,o⟩,t⟩
  rintro ⟨j,u,rfl⟩
  obtain ⟨t,v,r⟩ := (l _ _).mpr u
  obtain ⟨s,g,p⟩ := insert v ((rule_arg y t i i).mpr rfl)
  obtain ⟨_,b,n,o⟩ := merge v g
  obtain ⟨_,w,z⟩ := insert b ((rule_pair y _ (arg M) e i (cp i j)).mpr
    ⟨_,o _ _ _ p,_,n _ _ _ r,rfl⟩)
  obtain ⟨_,f,q⟩ := (h (cp i j) (ans i j)).mpr (by simp only [lo_cp,hi_cp])
  obtain ⟨_,g,n,o⟩ := merge w f
  exact insert g ((rule_comp _ _ _ _ _ _).mpr ⟨_,n _ _ _ z,o _ _ _ q⟩)

end FirstJump.Transfer.Internal

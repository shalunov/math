import IU885Commutation

/-! The actual quotient map and countability of each of its fibres.
The path address used by the machine also codes a finite modification.
The least such address supplies an internal injection on each class. -/

namespace InvariantsUniversality.Internal884.Q885
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {k i r n w p a b t c d q X G C L K u Q : M}

set_option maxHeartbeats 2800000 in
theorem path_exists (r : M) : ∀ n, n ∈ₘ ωₘ → ∃ w, w ∈ₘ ωₘ ∧ Path ∅ₘ ∅ₘ r n w := by
  refine omega_induction (fun n => ∃ w, w ∈ₘ ωₘ ∧ Path ∅ₘ ∅ₘ r n w) (by iu884_formula) ?_ ?_
  · obtain ⟨w,h,p⟩ := address_total (twice_graph (M:=M)) (next_nat zero_nat) zero_nat
    exact ⟨w,h,rooted ⟨_,mem_succ _,p⟩ r⟩
  rintro n h ⟨w,l,f⟩
  let m : Index M := ⟨n,h⟩
  let y : Index M := ⟨w,l⟩
  by_cases e : n ∈ₘ r
  · exact ⟨_,(push true (push true y)).property,advance f (appended y m true (iff_of_true e rfl))⟩
  · exact ⟨_,(push true (push false y)).property,
      advance f (appended y m false (iff_of_false e (by decide)))⟩

def Modification (x r w : M) := ∃ n, n ∈ₘ ωₘ ∧ Tail x r n ∧ Path ∅ₘ ∅ₘ r n w
def FirstCode (x r w : M) := w ∈ₘ ωₘ ∧ Modification x r w ∧
  ∀ j, j ∈ₘ w → ¬Modification x r j

theorem modification_inj {x s : M} (a : Tape r) (b : Tape s)
    (v : Modification x r w) (u : Modification x s w) : r = s := by
  obtain ⟨n,h,z,p⟩ := v
  obtain ⟨m,l,t,d⟩ := u
  obtain ⟨_,_,rfl,g⟩ := path_inj p d h l
  apply ZF.ext
  intro i
  by_cases e : i ∈ₘ n
  · exact g i e
  by_cases j : i ∈ₘ ωₘ
  · exact (z _ j e).symm.trans (t _ j e)
  · exact iff_of_false (mt (a i) j) (mt (b i) j)

set_option maxHeartbeats 4300000 in
theorem countable_class (h : Target q) : Embeds q ωₘ := by
  obtain ⟨x,_,g⟩ := h
  have ht (r : M) (u : r ∈ₘ q) : ∃ w, w ∈ₘ ωₘ ∧ FirstCode x r w := by
    obtain ⟨_,n,h,t⟩ := (g _).mp u
    obtain ⟨w,j,z⟩ := path_exists r _ h
    obtain ⟨V,v⟩ := separation ωₘ (Modification x r) (by iu884_formula)
    have y : w ∈ₘ V := (v _).mpr ⟨j,n,h,t,z⟩
    obtain ⟨i,e,o⟩ := foundation V (fun d => zero _ (d ▸ y))
    obtain ⟨l,m⟩ := (v _).mp e
    exact ⟨i,l,l,m,fun p a b => o p a ((v _).mpr ⟨nat_sub _ l _ a,b⟩)⟩
  have hu (r : M) (_ : r ∈ₘ q) (v w : M) (a : FirstCode x r v) (b : FirstCode x r w) :
      v = w := by
    rcases nat_compare _ a.1 _ b.1 with z|z|z
    · exact (b.2.2 _ z a.2.1).elim
    · exact z
    · exact (a.2.2 _ z b.2.1).elim
  obtain ⟨f,u,d⟩ := graph_of (FirstCode x) (by iu884_formula) ht hu
  refine ⟨f,u,fun r s w a b => ?_⟩
  obtain ⟨j,_,l,_⟩ := (d _ _).mp a
  obtain ⟨k,_,y,_⟩ := (d _ _).mp b
  exact modification_inj ((g _).mp j).1 ((g _).mp k).1 l y

def QuotientProjection (Q p : M) := MapOn p (power ωₘ) Q ∧
  (∀ r q, edge p r q ↔ Tape r ∧ EClass r q) ∧
  ∀ q, q ∈ₘ Q → (∃ r, edge p r q) ∧ (∀ r, edge p r q ↔ r ∈ₘ q) ∧ Embeds q ωₘ

theorem quotient_projection (c : Classes Q) : ∃ p, QuotientProjection Q p := by
  have ht (x : M) (t : x ∈ₘ power ωₘ) : ∃ q, q ∈ₘ Q ∧ EClass x q := by
    obtain ⟨q,e⟩ := eclass_exists x
    exact ⟨q,(c _).mpr ⟨x,power_spec.mp t,e⟩,e⟩
  obtain ⟨p,u,f⟩ := graph_of EClass (by iu884_formula) ht (fun _ _ _ _ => eq_of_eclass)
  have e (r q : M) : edge p r q ↔ Tape r ∧ EClass r q :=
    (f _ _).trans (and_congr_left fun _ => power_spec)
  refine ⟨p,u,e,fun q h => ?_⟩
  obtain ⟨x,t,k⟩ := (c _).mp h
  refine ⟨⟨x,(e _ _).mpr ⟨t,k⟩⟩,?_,countable_class ((c _).mp h)⟩
  intro r
  rw [e]
  exact ⟨fun v => (v.2 _).mpr ⟨v.1,∅ₘ,zero_nat,fun _ _ _ => Iff.rfl⟩,
    fun v => ⟨((k _).mp v).1,same_class k v⟩⟩

/-- Scoped result for §8.8.5 on the original internal objects.
No representation hypothesis, compiler axiom or standardness requirement. -/
theorem internal_quotient_commutation_8_8_5
    (M : Type u) [lang.Structure M] [ZF M] (ad : AD M) :
    ∃ D Q p : M, Degrees D ∧ Classes Q ∧ QuotientProjection Q p ∧
      ∀ F, MapOn F D Q → ∃ B, UniformSlices F B ∧
        (∀ b, Tape b → ∃ r x, Tape r ∧ Interleave b r x ∧ Computes x b ∧ StableAt F x) ∧
        ∀ W, Ultra Q W → MartinImage F Q W → Commutes Q W := by
  obtain ⟨D,Q,d,q,h⟩ := receiver_and_fair_commutation_8_8_5 M ad
  obtain ⟨p,e⟩ := quotient_projection q
  exact ⟨D,Q,p,d,q,e,h⟩

end InvariantsUniversality.Internal884.Q885

import FourUniversal1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t : ZFSet.{u}} (v : Levels M l a b c t)
    (D : FirstStages M a c t) {G : Set D.full.Conditions}

include B v in
theorem four_in_extension {N S} (U : Space N) (inc : M ⊆ N)
    (seq : Sequences N omega c S) (small : Below N S c) : UniversalFour N c := by
  have h := (v.steps B).2.2.square B
  have k := h.mem
  have u := B.idBound k
  have b := B.space.prod k k
  have w := h.mul B k k u u
  have r := B.space.prod k b
  have m := B.space.prod k r
  obtain ⟨C,cm,o⟩ := h.mul B r k (h.mul B k b u w) u
  obtain ⟨F,fm,f⟩ := small
  have d : Tags N (triples c) S c F C := ⟨inc r,inc k,fm,inc cm,seq,f,o⟩
  obtain ⟨A,p⟩ := face_addresses B v
  let V := fun i => relation (quads c) omega (fun e n => pair e n ∈ A i)
  have q : Addresses N c V := by
    refine ⟨fun i => inc (B.restrictFn m B.nat (p.mem i)),?_,?_⟩
    · intro e l
      obtain ⟨i,n,a,b⟩ := p.covers _ l
      exact ⟨i,n,a,rel_mem.mpr ⟨l,a,b⟩⟩
    exact fun i e z r n x y a b => p.unique i e z r n x y (rel_mem.mp a).2.2 (rel_mem.mp b).2.2
  exact universal_from_addresses U (inc B.nat) h.inf.1.1 (h.nat omega_zero) d q
    (fun _ _ _ t => (rel_mem.mp t).2.1)

include B v in
theorem prep_universal (g : Generic D.full G) :
    UniversalFour (extension D.prep (D.m3.left G)) c := by
  have q := (D.m3.project (B.axioms.basic.checkFragment D.full).toGroundBase g).1
  obtain ⟨_,_,_,_,_,_,s,F,m,f,_⟩ := prep_arithmetic B v D g
  exact four_in_extension B v (generic_space B.axioms q)
    (stock_in_extension D.prep q B.axioms.basic) s ⟨F,m,f⟩

include B v in
theorem m3_universal (g : Generic D.full G) : UniversalFour (extension D.full G) c := by
  have u := generic_space B.axioms g
  have inc := stock_in_extension D.full g B.axioms.basic
  obtain ⟨F,m,f⟩ := B.grid_small
  obtain ⟨_,s,k⟩ := sequences_in_continuum u (inc B.nat) (inc v.third.1)
    v.third.2.1.2.1.1 (first_continuum B v D g) ⟨F,inc m,f⟩
  exact four_in_extension B v u inc s k

include B v in
theorem lmsw56a (g : Generic D.full G) :
    let N := extension D.full G
    Next N omega a ∧ Next N a b ∧ Next N b c ∧ PowerSize N omega c ∧
      (∀ i : Fin 4, faceGraph c i ∈ M ∧ faceGraph c i ∈ N ∧
        IsFunc (quads c) (triples c) (faceGraph c i)) ∧ UniversalFour N c := by
  obtain ⟨x,y,z,h⟩ := first_arithmetic_complete B v D g
  exact ⟨x,y,z,h,(first_faces B v D g).1,m3_universal B v D g⟩

include B in
theorem m3_model :
    ∃ a b c t, Levels M l a b c t ∧ ∃ D : FirstStages M a c t,
      ∀ G, Generic D.full G →
        let N := extension D.full G
        Next N omega a ∧ Next N a b ∧ Next N b c ∧ PowerSize N omega c ∧ UniversalFour N c := by
  obtain ⟨a,b,c,t,v⟩ := B.levels
  obtain ⟨D⟩ := m3_exists B v
  refine ⟨a,b,c,t,v,D,fun G g => ?_⟩
  obtain ⟨x,y,z,k,_,f⟩ := lmsw56a B v D g
  exact ⟨x,y,z,k,f⟩

end IU1634.Internal

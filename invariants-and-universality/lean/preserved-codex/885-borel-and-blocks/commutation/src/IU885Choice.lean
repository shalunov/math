import IU885Quotient

/-! Encode opens by tapes of finite binary addresses, and use internal
AD for countable choice of those tapes. The resulting sequence is a
single graph of open sets in the same membership model. -/

namespace InvariantsUniversality.Internal884.Q885
open ZF InvariantsUniversality.Internal884.Bind
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {R r k U x w i j n V z : M}

theorem tape_choices (ad : AD M)
    (h : ∀ i, i ∈ₘ ωₘ → ∃ z, Tape z ∧ edge R i z) :
    ∃ S, Graph S ωₘ Tape ∧ ∀ i z, edge S i z → edge R i z := by
  let P := fun (i : Index M) (z : Bitstream M) => op i.v z.v ∈ₘ R
  have d : IU821FO.ChoiceDef (model M) P := by
    intro Γ A i y v u
    exact (v.v.ord u.v).mem (IU823FO.V.const (M:=model M) (A:=A) R)
  have t (i : Index M) : ∃ z, P i z := by
    obtain ⟨z,a,b⟩ := h _ i.ok
    exact ⟨⟨z,a⟩,edge_iff.mp b⟩
  obtain ⟨G,g⟩ := IU821FO.real_choice (history_AD ad) d t
  let value := fun i => (IU821FO.entry (model M) G (IU823FO.asN (model M) i)).v
  have a : IU823FO.V (IU823FO.base (model M)) value :=
    (IU821FO.entryD (IU823FO.V.const G) (IU823FO.Num.norm (IU823FO.V.root _))).v
  obtain ⟨S,s⟩ := IU823FO.replace (M:=model M) ωₘ ((IU823FO.V.root _).ord a)
  have e (p : M) : p ∈ₘ S ↔ ∃ i, i ∈ₘ ωₘ ∧ p = op i (value i) := s p
  have f (i z : M) : edge S i z ↔ i ∈ₘ ωₘ ∧ z = value i := by
    rw [edge_iff,e]
    refine ⟨?_,by rintro ⟨v,rfl⟩;exact ⟨_,v,rfl⟩⟩
    rintro ⟨j,v,y⟩
    obtain ⟨rfl,u⟩ := op_inj y
    exact ⟨v,u⟩
  refine ⟨S,⟨?_,fun i b => ⟨_,(f _ _).mpr ⟨b,rfl⟩⟩,?_⟩,?_⟩
  · intro p hp
    obtain ⟨i,b,y⟩ := (e _).mp hp
    exact ⟨i,value i,b,(IU821FO.entry (model M) G (IU823FO.asN (model M) i)).sub,op_spec.mpr y⟩
  · intro i x y q v
    exact ((f _ _).mp q).2.trans ((f _ _).mp v).2.symm
  · intro i z p
    obtain ⟨u,rfl⟩ := (f _ _).mp p
    let j : Index M := ⟨i,u⟩
    have eq : IU823FO.asN (model M) i = j := IU823FO.asN_v j
    unfold value
    rw [eq]
    exact edge_iff.mpr (g j)

def Branch (z x : M) :=
  ∃ n w, n ∈ₘ ωₘ ∧ Path ∅ₘ ∅ₘ x n w ∧ w ∈ₘ z
def CodesOpen (U z : M) :=
  ∀ x, x ∈ₘ U ↔ Tape x ∧ Branch z x

theorem codes_unique (a : CodesOpen U z) (b : CodesOpen V z) : U = V :=
  ZF.ext fun _ => (a _).trans (b _).symm

set_option maxHeartbeats 2600000 in
theorem encode_open (h : OpenBits ωₘ U) : ∃ z, Tape z ∧ CodesOpen U z := by
  let P := fun w => ∃ n r, n ∈ₘ ωₘ ∧ Path ∅ₘ ∅ₘ r n w ∧ Forced n r U
  obtain ⟨z,e⟩ := separation ωₘ P (by iu884_formula)
  refine ⟨z,fun _ a => ((e _).mp a).1,fun x => ?_⟩
  constructor
  · intro p
    obtain ⟨n,hn,t⟩ := h.prefix p
    obtain ⟨w,b,d⟩ := path_exists x _ hn
    exact ⟨power_spec.mp (h.1 _ p),_,_,hn,d,(e _).mpr ⟨b,_,_,hn,d,t⟩⟩
  rintro ⟨t,n,w,b,d,a⟩
  obtain ⟨_,m,r,l,p,y⟩ := (e _).mp a
  exact y x t (path_inj p d l b).2.2.2

def Covering (A k U : M) := Budget U k ∧ Sub A U
def Layers (A S : M) :=
  MapOn S ωₘ (power (power ωₘ)) ∧ ∀ k U, edge S k U → Covering A k U

set_option maxHeartbeats 4800000 in
theorem layers (ad : AD M) {A : M} (a : Sub A (power ωₘ))
    (v : FairNull ωₘ (fun x => x ∈ₘ A)) : ∃ S, Layers A S := by
  let P := fun k z => ∃ U, Covering A k U ∧ CodesOpen U z
  obtain ⟨R,e⟩ := separation (prod ωₘ (power ωₘ))
    (fun p => ∃ k z, IsOP k z p ∧ P k z) (by iu884_formula)
  have eq (k z : M) : edge R k z ↔ (k ∈ₘ ωₘ ∧ Tape z) ∧ P k z := by
    rw [edge_iff,e,op_mem,power_spec]
    refine and_congr_right fun _ => ⟨?_,fun t => ⟨_,_,op_spec.mpr rfl,t⟩⟩
    rintro ⟨_,_,l,o⟩
    obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp l)
    exact o
  have h (k : M) (hk : k ∈ₘ ωₘ) : ∃ z, Tape z ∧ edge R k z := by
    obtain ⟨U,o,d,c⟩ := v _ hk
    obtain ⟨z,t,p⟩ := encode_open o
    exact ⟨z,t,(eq _ _).mpr ⟨⟨hk,t⟩,U,⟨(budget_iff _ _).mpr ⟨o,c⟩,
      fun _ u => d _ (power_spec.mp (a _ u)) u⟩,p⟩⟩
  obtain ⟨T,w,j⟩ := tape_choices ad h
  let B := fun k U => ∃ z, edge T k z ∧ CodesOpen U z
  have ht (k : M) (hk : k ∈ₘ ωₘ) : ∃ U, U ∈ₘ power (power ωₘ) ∧ B k U := by
    obtain ⟨z,l⟩ := w.2.1 _ hk
    obtain ⟨U,u,p⟩ := ((eq _ _).mp (j _ _ l)).2
    exact ⟨U,power_spec.mpr u.1.1.1,z,l,p⟩
  have hu (k : M) (_ : k ∈ₘ ωₘ) (U V : M) (r : B k U) (s : B k V) : U = V := by
    obtain ⟨z,l,p⟩ := r
    obtain ⟨_,l',p'⟩ := s
    obtain rfl := w.2.2 _ _ _ l l'
    exact codes_unique p p'
  obtain ⟨S,u,f⟩ := graph_of B (by iu884_formula) ht hu
  refine ⟨S,u,fun k U l => ?_⟩
  obtain ⟨_,z,o,g⟩ := (f _ _).mp l
  obtain ⟨V,b,d⟩ := ((eq _ _).mp (j _ _ o)).2
  exact codes_unique d g ▸ b

end InvariantsUniversality.Internal884.Q885

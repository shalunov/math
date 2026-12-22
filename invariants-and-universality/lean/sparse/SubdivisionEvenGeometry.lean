module

public import SubdivisionGirthUpper
public import Mathlib.Order.RelIso.Basic

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root
variable {V W : Type u}

theorem TwoEarlierOrder.ofIso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : TwoEarlierOrder G) : TwoEarlierOrder H := by
  obtain ⟨R,hw,hc⟩ := h
  let _ : IsWellOrder V R := hw
  let Q : W → W → Prop := fun a b => R (e.symm a) (e.symm b)
  refine ⟨Q,RelIso.IsWellOrder.preimage R e.symm.toEquiv,?_⟩
  intro v
  let g : {w : W // H.Adj v w ∧ Q w v} → {w : V // G.Adj (e.symm v) w ∧ R w (e.symm v)} :=
    fun x => ⟨e.symm x.1,e.symm.toHom.map_adj x.2.1,x.2.2⟩
  have hg : Function.Injective g := by
    intro a b h
    exact Subtype.ext (e.symm.injective (congrArg Subtype.val h))
  exact (Cardinal.mk_le_of_injective hg).trans (hc (e.symm v))

namespace UniformSubdivision
open EdgeOrientation
variable {G : SimpleGraph V}

def parity (n : ℕ) : UniformVertex G n → Fin 2
  | .inl _ => 0
  | .inr (_,i) => ⟨(i.val+1) % 2,by omega⟩

theorem bipartite_even (n : ℕ) (he : Even (n+2)) : BipartiteWitness (graph G n) := by
  obtain ⟨k,hk⟩ := he
  refine ⟨parity n,?_⟩
  rintro (x|⟨e,i⟩) (y|⟨f,j⟩) h he
  · exact h
  · rcases h with ⟨_,h₀⟩ | ⟨_,h₁⟩
    · have he' : 0 = (j.val+1)%2 := congrArg Fin.val he
      omega
    · have he' : 0 = (j.val+1)%2 := congrArg Fin.val he
      omega
  · rcases h with ⟨_,h₀⟩ | ⟨_,h₁⟩
    · have he' : (i.val+1)%2 = 0 := congrArg Fin.val he
      omega
    · have he' : (i.val+1)%2 = 0 := congrArg Fin.val he
      omega
  · have he' : (i.val+1)%2 = (j.val+1)%2 := congrArg Fin.val he
    rcases h.2 with h | h <;> omega

/-- Put all original vertices first, each block in an arbitrary well-order.
The entire degree of each later vertex is already two. -/
theorem old_first_two_earlier (n : ℕ) :
    ∃ R : UniformVertex G n → UniformVertex G n → Prop,
      IsWellOrder (UniformVertex G n) R ∧
      (∀ x : V, ∀ e : G.edgeSet, ∀ i : Fin (n+1), R (.inl x) (.inr (e,i))) ∧
      ∀ v, Cardinal.mk {w : UniformVertex G n // (graph G n).Adj v w ∧ R w v} ≤ 2 := by
  let R : UniformVertex G n → UniformVertex G n → Prop :=
    Sum.Lex WellOrderingRel WellOrderingRel
  refine ⟨R,(inferInstance : IsWellOrder _ (Sum.Lex WellOrderingRel WellOrderingRel)),
    fun x e i => Sum.Lex.sep x (e,i),?_⟩
  rintro (x|⟨e,i⟩)
  · have h : IsEmpty {w : UniformVertex G n // (graph G n).Adj (.inl x) w ∧ R w (.inl x)} :=
      ⟨by rintro ⟨(y|p),ha,hr⟩
          · exact ha.elim
          · cases hr⟩
    let _ := h
    simp
  · let f : {w : UniformVertex G n // (graph G n).Adj (.inr (e,i)) w ∧ R w (.inr (e,i))} →
      (graph G n).neighborSet (.inr (e,i)) := fun w => ⟨w.1,w.2.1⟩
    have hf : Function.Injective f := by
      intro a b h
      exact Subtype.ext (congrArg (fun w : (graph G n).neighborSet (.inr (e,i)) => w.val) h)
    exact (Cardinal.mk_le_of_injective hf).trans (mid_valency n e i).le

theorem two_earlier (n : ℕ) : TwoEarlierOrder (graph G n) := by
  obtain ⟨R,hw,_,hc⟩ := old_first_two_earlier (G := G) n
  exact ⟨R,hw,hc⟩

end UniformSubdivision

variable {I : Type u} [Nonempty I] {κ : Cardinal.{u}} {b : I → Cardinal.{u}}

/-- Every root-test graph has a triangle, even if all original coordinate
graphs are edgeless: use its hub and two vertices from the padding clique. -/
theorem rawFork_has_triangle (s : Scales I κ b) (X : Tuple b) :
    ∃ A : Fin 3 ↪ RootFork (fun i => (X i).verts) (Pad b),
      ∀ i, (rawFork X).Adj (A i) (A (nextFin i)) := by
  classical
  let k : I := Classical.ofNonempty
  have hk : Nonempty (Pad b k) := by
    apply Cardinal.mk_ne_zero_iff.mp
    rw [Cardinal.mk_out]
    exact (Cardinal.aleph0_pos.trans_le (s.infinite k)).ne'
  let p : Pad b k := Classical.choice hk
  let x : PaddedFan (X k).verts (Pad b k) := none
  let y : PaddedFan (X k).verts (Pad b k) := some (.inr (p,false))
  let z : PaddedFan (X k).verts (Pad b k) := some (.inr (p,true))
  have hxy : x ≠ y := by simp [x,y]
  have hxz : x ≠ z := by simp [x,z]
  have hyz : y ≠ z := by
    intro h
    exact Bool.noConfusion (congrArg Prod.snd (Sum.inr.inj (Option.some.inj h)))
  let f : Fin 3 ↪ PaddedFan (X k).verts (Pad b k) := ⟨tri x y z,tri_inj hxy hyz hxz⟩
  let G : ∀ i, SimpleGraph ((X i).verts) := fun i => (X i).graph
  refine ⟨f.trans (intoFork G (Pad b) k).toEmbedding,?_⟩
  intro i
  apply (intoFork G (Pad b) k).toHom.map_adj
  change (paddedFan (X k).graph (Pad b k)).Adj (f i) (f (nextFin i))
  fin_cases i
  · trivial
  · change (Sum.inr (p,false) : Padded (X k).verts (Pad b k)) ≠ Sum.inr (p,true)
    intro h
    exact Bool.noConfusion (congrArg Prod.snd (Sum.inr.inj h))
  · trivial

/-- Literal geometry sentence following Edition VII uni:val:root. The
three assertions use a standard two-color witness, shortest simple-cycle
length, and an actual well-order, with no cardinality restriction. -/
theorem packUniform_even_geometry (n : ℕ) (s : Scales I κ b) (X : Tuple b)
    (hn : Even (n+2)) :
    BipartiteWitness (packUniform n s X).base.graph ∧
    ExactGirth (packUniform n s X).base.graph (3*(n+2)) ∧
    TwoEarlierOrder (packUniform n s X).base.graph := by
  let e := packUniformIso n s X
  obtain ⟨A,ha⟩ := rawFork_has_triangle s X
  exact ⟨(UniformSubdivision.bipartite_even (G := rawFork X) n hn).ofIso e,
    (UniformSubdivision.exact_girth_of_triangle n A ha).ofIso e,
    (UniformSubdivision.two_earlier (G := rawFork X) n).ofIso e⟩

#print axioms packUniform_even_geometry

end IU.Root

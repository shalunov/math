import B2ProbeProgram
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {s₀ : SharpTruthFrame V X B} {g₀ : V.obj} {a₀ b₀ i₀ t₀ j₀ : Nat}

theorem cutProgram.valid (p : cutProgram V P e k) (s : markedFrame V s₀) :
    sharpLiteralSyntax V P s₀.C s₀.EL s₀.ER s₀.ML s₀.MR s₀.Mk s₀.Fl s₀.Fr s₀.Bdy := by
  obtain ⟨⟨Q,q⟩,_⟩ := s
  have u := V.laws.ext P Q (fun z => (p.cells _).trans (q.1 _).symm)
  exact u.symm ▸ q

theorem cutProgram.code (p : cutProgram V P e k) (s : markedFrame V s₀) (i : Nat) :
    V.mem (sharpProgramCode V e k i) s₀.C :=
  ((p.valid s).2.1 _).mpr ⟨e,k,_,p.table,p.heights,sharp_tag_natural V i,rfl,p.ranked,p.grammar⟩

theorem cutProgram.row (p : cutProgram V P e k) (i t : Nat) (v : V.obj) :
    sharpTagAt V e (sharpTag V t) (sharpTag V i) v ↔
      ∃ j, (t,i,j) ∈ cutSlots ∧ v = sharpTag V j := by
  refine (p.tags _ _ _).trans ⟨?_,?_⟩
  · rintro ⟨x,y,z,r,u,v,h⟩
    obtain rfl := sharp_tag_injective V u
    obtain rfl := sharp_tag_injective V v
    exact ⟨z,r,h⟩
  exact fun ⟨j,h,z⟩ => ⟨_,_,j,h,rfl,rfl,z⟩

theorem cutProgram.atom (p : cutProgram V P e k) (s : markedFrame V s₀)
    (i t : Nat) (r : V.Rel s₀.C V.omega R (sharpRootRead V (sharpTag V t))) (v : V.obj) :
    V.atPair R (sharpProgramCode V e k i) v ↔ ∃ j, (t,i,j) ∈ cutSlots ∧ v = sharpTag V j := by
  refine Iff.trans ?_ (p.row i t v)
  constructor
  · intro u
    exact (sharp_literal_root_read V _ _ _ _ _).mp
      ((r.2 _ _ (p.code s i) (sharp_rel_bound_cross r u).2).mp u)
  intro u
  obtain ⟨j,_,rfl⟩ := (p.row _ _ _).mp u
  exact (r.2 _ _ (p.code s i) (sharp_tag_natural V j)).mpr
    ((sharp_literal_root_read V _ _ _ _ _).mpr u)

theorem cutProgram.child (p : cutProgram V P e k) (s : markedFrame V s₀)
    (i t : Nat) (r : V.Rel s₀.C s₀.C R (sharpChildRead V (sharpTag V t))) (v : V.obj) :
    V.atPair R (sharpProgramCode V e k i) v ↔
      ∃ j, (t,i,j) ∈ cutSlots ∧ v = sharpProgramCode V e k j := by
  constructor
  · intro u
    obtain ⟨x,rfl,w⟩ := (sharp_literal_child_read V e k (sharpTag V i) _ _).mp
      ((r.2 _ _ (p.code s i) (sharp_rel_bound_cross r u).2).mp u)
    obtain ⟨j,l,rfl⟩ := (p.row _ _ _).mp w
    exact ⟨j,l,rfl⟩
  rintro ⟨j,t,rfl⟩
  exact (r.2 _ _ (p.code s i) (p.code s j)).mpr
    ((sharp_literal_child_read V _ _ _ _ _).mpr ⟨_,rfl,(p.row _ _ _).mpr ⟨j,t,rfl⟩⟩)


end IU13B2.Dyadic.InternalTree.Loom

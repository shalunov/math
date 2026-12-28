import IU13BBranchMaster

namespace IU13B1.Motion
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short

open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}

open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}

variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}

variable {A₀ : Stock V} {w m h i c e C' a' p' q' : V.obj} {yes : Bool} {θ : Formula}

variable (o : Desk A₀ T X P Q S)
variable (m₀ : Frame A₀ P Q C' E)


/-- Local reader for a given enumeration, pairing function and scan matrix. -/
def Matrix (V : ZFCModel.{0}) (C' d π v b : V.obj) :=
  ∃ B, Labels V C' B ∧ (∀ i, V.mem i V.omega → ∃ z, V.atPair B i z) ∧
  ∀ z p, V.mem p C' → (V.atPair b z p ↔
    ∃ i n, V.mem i V.omega ∧ V.mem n V.omega ∧ V.atPair d n p ∧
      Bit V π v i n ∧ V.atPair B i z)

theorem read_matrix {W' : ZFCModel.{0}} {ι : Inclusion V W'} {O' : W'.obj}
    (k : Visible ι O' Z) (hb : t ∈ Z) (l : Induced V T C' E Z)
    (md : V.Map d V.omega A) (h : Matrix V C' d π v b) :
    real W' (interpret W' O' (ι.j b)) ∧
      ∀ i, V.mem i V.omega → (W'.mem (ι.j i) (interpret W' O' (ι.j b)) ↔
        Scan V π v (Stream V d Z) i) := by
  obtain ⟨B,lb,tot,e⟩ := h
  have iff₀ (a : W'.obj) :
      W'.mem a (interpret W' O' (ι.j b)) ↔
      ∃ i, V.mem i V.omega ∧ ι.j i = a ∧ Scan V π v (Stream V d Z) i := by
    rw [visible_members k]
    constructor
    · rintro ⟨z,⟨p,hp,r⟩,rfl⟩
      obtain ⟨i,n,j,n₁,e₀,g,c₁⟩ := (e _ _ (l.valid _ hp)).mp r
      refine ⟨i,j,(Sparse.label k hb (l.valid _ hb) ⟨B,lb,c₁⟩).symm,n,⟨n₁,?_⟩,g⟩
      exact (map_at md e₀).symm ▸ hp
    rintro ⟨i,j,rfl,n,⟨m₁,y₁⟩,b₁⟩
    obtain ⟨z,y⟩ := tot _ j
    exact ⟨z,⟨_,y₁,(e _ _ (l.valid _ y₁)).mpr ⟨i,n,j,m₁,(md.2 _ m₁).2,b₁,y⟩⟩,
      Sparse.label k hb (l.valid _ hb) ⟨B,lb,y⟩⟩
  refine ⟨(W'.laws.power_spec _ _).mpr ?_,?_⟩
  · intro a e₀
    obtain ⟨i,j,rfl,_⟩ := (iff₀ a).mp e₀
    exact (Reading.digit ι _).mpr ⟨_,j,rfl⟩
  intro i hi
  rw [iff₀]
  exact ⟨fun ⟨j,_,eq,m⟩ => ι.inj _ _ eq ▸ m,fun m => ⟨_,hi,rfl,m⟩⟩

end IU13B1.Motion

import IU13BMoveMaster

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


/-- A canonical graph name on triples uses the first assignment of the
supporting triple. It never takes graph rows from a hand or a stem. -/
def Entries (V : ZFCModel.{0}) (C' f : V.obj) :=
  ∀ p v, V.mem p C' → V.atPair f v p →
    ∃ a b l, p = V.ordered a b ∧ V.mem l a ∧ Checked V C' l v

theorem names (V : ZFCModel.{0}) (C' : V.obj) :
    ∃ f, Entries V C' f ∧ ∀ a b, V.mem (V.ordered a b) C' →
      ∀ l, V.mem l a → ∃ v, Checked V C' l v ∧ V.atPair f v (V.ordered a b) := by
  let W₀ := V.sUnion (V.sUnion (V.sUnion C'))
  obtain ⟨N,h,k⟩ := family (x := W₀) (fun i _ => labels_total V C' i)
  obtain ⟨f,b⟩ := V.relate (V.sUnion (V.sUnion N)) C' (V.env N)
    (fun s => ∃ a d l, s 1 = V.ordered a d ∧ V.mem l a ∧ V.atPair (s 2) l (s 0))
    (by int16410)
  refine ⟨f,?_,?_⟩
  · intro p v j e₀
    obtain ⟨_,_,i,_,u⟩ := b.1 _ e₀
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) u
    obtain ⟨a,d,l,g,z,w₀⟩ := (b.2 _ _ i j).mp e₀
    exact ⟨a,d,l,g,z,N,h,w₀⟩
  intro a d i l z
  have w₀ : V.mem l W₀ := (V.laws.union_spec _ _).mpr
    ⟨a,(V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr
      ⟨_,i,(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,z⟩
  obtain ⟨v,m⟩ := k l w₀
  exact ⟨v,⟨N,h,m⟩,(b.2 _ _ (second_bound m) i).mpr ⟨_,_,_,rfl,z,m⟩⟩

theorem graph_read {W' : ZFCModel.{0}} {ι : Inclusion V W'} {O' : W'.obj}
    (k : Visible ι O' Z) (hb : t ∈ Z) (d : Entries V C' f)
    (l : Induced V T C' E Z)
    (u : W'.atPair (interpret W' O' (ι.j f)) (ι.j x) (ι.j y)) :
    ∃ a b, V.ordered a b ∈ Z ∧ V.atPair a x y := by
  change W'.mem (W'.ordered (ι.j x) (ι.j y)) _ at u
  rw [← ι.ordered] at u
  obtain ⟨v,⟨p,i,j⟩,e₀⟩ := (visible_members k _ _).mp u
  obtain ⟨a,c₁,z,rfl,m,h⟩ := d p v (l.valid _ i) j
  have eq := ι.inj _ _ ((Sparse.label k hb (l.valid _ hb) h).symm.trans e₀)
  subst z
  exact ⟨a,c₁,i,m⟩

end IU13B1.Motion

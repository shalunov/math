import GroupDiagrams1796

/-! Reading the multiplication and neighborhood relations of a dense
subgroup from three genuine names, without enumerating the ambient group.
Word identities are equivalent on the two sides of this dense inclusion. -/
noncomputable section
namespace IU1796.GroupDiagram
open Cardinal Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open InvariantsUniversality.ModelHistory InvariantsUniversality.LeftCompletion
universe u v w
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]
  {M : Hull.{u}} {G : Generic M B} {X : Type v} {D : Type w}
  [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
  [Group D] [TopologicalSpace D]

theorem identities (f : D →* X) (emb : IsEmbedding f) (dense : DenseRange f)
    (T : Set GroupIdentity) :
    SatisfiesGroupIdentities D T ↔ SatisfiesGroupIdentities X T := by
  constructor
  · intro laws w hw a
    have h : DenseRange (Pi.map (fun _ : Fin w.1 => f)) := DenseRange.piMap (fun _ => dense)
    apply isClosed_property h (isClosed_eq w.2.1.continuous_eval w.2.2.continuous_eval) _ a
    intro g
    change w.2.1.eval (f ∘ g) = w.2.2.eval (f ∘ g)
    rw [← GroupWord.map_eval,← GroupWord.map_eval,laws w hw g]
  · intro laws w hw a
    apply emb.injective
    rw [GroupWord.map_eval,GroupWord.map_eval,laws w hw]

def triple (x y z : Name B) : Name B := pair (pair x y) z

lemma together {x y z x' y' z' : Name B}
    (a : Same G x x') (b : Same G y y') (c : Same G z z') :
    Same G (triple x y z) (triple x' y' z') :=
  G.mono (pair_congr (pair_congr (inf_le_left.trans inf_le_left)
    (inf_le_left.trans inf_le_right)) inf_le_right) (G.meet (G.meet a b) c)

def ReadsGroup (G : Generic M B) (κ : Cardinal.{u}) (raw : X → Name B)
    (p u : Name B) (V : Trace M (Color κ) → Set X) : Prop :=
  Own M p ∧ Own M u ∧ (∀ x, Own M (raw x)) ∧
  (∀ x y, Same G (raw x) (raw y) ↔ x = y) ∧
  (∀ x y z, In G (triple (raw x) (raw y) (raw z)) p ↔ x * y = z) ∧
  (∀ i x, In G (raw x) (Raw.read u i.val) ↔ x ∈ V i) ∧
  (𝓝 (1 : X)).HasBasis (fun _ : Trace M (Color κ) => True) V

def ReadsDense (G : Generic M B) (κ : Cardinal.{u}) (raw : X → Name B)
    (f : D →* X) (d : Trace M (Color κ) → D) (L : Name B) : Prop :=
  IsEmbedding f ∧ DenseRange f ∧ Function.Surjective d ∧ Own M L ∧
  ∀ i, Same G (Raw.read L i.val) (raw (f (d i)))

def tripleTable (κ : Cardinal.{u}) (p L : Name B) (i j k : Color κ) : B :=
  mem (triple (Raw.read L i) (Raw.read L j) (Raw.read L k)) p

def testTable (κ : Cardinal.{u}) (u L : Name B) (i j : Color κ) : B :=
  mem (Raw.read L j) (Raw.read u i)

theorem readback (κ : Cardinal.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M B,
    ∀ (X : Type v) [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
      (D : Type w) [Group D] [TopologicalSpace D]
      (raw : X → Name B) (p u : Name B) (V : Trace M (Color κ) → Set X)
      (f : D →* X) (d : Trace M (Color κ) → D) (L : Name B),
      ReadsGroup G κ raw p u V → ReadsDense G κ raw f d L →
      (∃ P : Data G κ D, P.d = d ∧ ∀ i, P.U i = f ⁻¹' V i) ∧
      ∀ T : Set GroupIdentity, SatisfiesGroupIdentities D T ↔ SatisfiesGroupIdentities X T := by
  filter_upwards [diagonal fun p : Name B => diagonal fun L => has (tripleTable κ p L),
    diagonal fun u : Name B => diagonal fun L => has (testTable κ u L)]
    with M a b G X _ _ _ _ D _ _ raw p u V f d L group dense
  obtain ⟨hp,hu,_,_,mul,test,basis⟩ := group
  obtain ⟨emb,hd,onto,hL,read⟩ := dense
  refine ⟨⟨⟨d,onto,fun i => f ⁻¹' V i,?_,⟨_,a p hp L hL,?_⟩,⟨_,b u hu L hL,?_⟩⟩,rfl,
    fun _ => rfl⟩,identities f emb hd⟩
  · rw [emb.isInducing.nhds_eq_comap,map_one]
    exact basis.comap f
  · intro i j k
    have e := together (read i) (read j) (read k)
    have t := mul (f (d i)) (f (d j)) (f (d k))
    rw [← map_mul,emb.injective.eq_iff] at t
    exact Iff.trans ⟨fun h => In.move h e (reflexive G p),
      fun h => In.move h e.symm (reflexive G p)⟩ t
  · intro i j
    exact Iff.trans ⟨fun h => In.move h (read j) (reflexive G _),
      fun h => In.move h (read j).symm (reflexive G _)⟩ (test i (f (d j)))

end IU1796.GroupDiagram

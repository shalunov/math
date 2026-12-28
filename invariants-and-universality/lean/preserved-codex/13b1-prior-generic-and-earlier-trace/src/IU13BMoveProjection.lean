import IU13BMoveAdvance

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


theorem project (d : Cuts V T) (hp : V.mem P T) (m : V.Map w V.omega S)
    (k : V.Product V.omega P K) (u : V.mem v T) (l : V.Map v V.omega K)
    (h : V.app v V.empty = V.ordered V.empty p)
    (e : ∀ i, V.mem i V.omega → Advance V P Q N w (V.app v i) (V.app v (V.succ i))) :
    ∃ f, V.mem f T ∧ V.Map f V.omega P ∧ V.app f V.empty = p ∧
      ∀ n, V.mem n V.omega → V.sub (V.app f n) (V.app f (V.succ n)) ∧
        InternalTree.Resolved V P Q N (V.app w n) (V.app f (V.succ n)) := by
  obtain ⟨f,mf,r⟩ := d.rows hp u
  have rows : ∀ n, V.mem n V.omega → ∃ a, V.atPair v n (V.ordered n a) := by
    have aux := V.induct (V.env v) (fun t => ∃ a b, V.atPair (t 1) (t 0) b ∧ b = V.ordered (t 0) a)
      (by int16410) ⟨p,_,(l.2 _ V.laws.infinity.1.1).2,h⟩
      (by
        rintro i hi ⟨a,b,y,rfl⟩
        obtain ⟨n,x,q,s,b₁,b₂,_⟩ := e i hi
        obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) ((map_at l y).symm.trans b₁)
        exact ⟨q,_,(l.2 _ (V.laws.infinity.1.2 _ hi)).2,b₂⟩)
    intro i hi
    obtain ⟨a,b,q,rfl⟩ := aux i hi
    exact ⟨a,q⟩
  obtain ⟨g,b,z⟩ := select r (by
    intro n hn
    obtain ⟨a,y⟩ := rows n hn
    exact ⟨a,((product_entry k _ _).mp (pair_domain l y).2).2,y⟩)
  have eq : f = g := by
    apply V.laws.ext
    intro t
    constructor
    · intro y
      obtain ⟨n,a,i,j,rfl⟩ := r.1 _ y
      have e₀ := (ordered_inj (M := V) ((map_at l ((r.2 _ _ i j).mp y)).symm.trans
        (map_at l (z _ i)))).2
      exact e₀.symm ▸ (b.2 _ i).2
    intro y
    obtain ⟨n,i,rfl⟩ := b.1 _ y
    exact (r.2 _ _ i (b.2 _ i).1).mpr (z _ i)
  subst f
  refine ⟨_,mf,b,(ordered_inj (M := V) ((map_at l (z _ V.laws.infinity.1.1)).symm.trans h)).2,?_⟩
  intro i hi
  obtain ⟨n,a,q,s,y,j,k₀,t₀⟩ := e i hi
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) ((map_at l (z _ hi)).symm.trans y)
  rw [map_at m k₀,(ordered_inj (M := V)
    ((map_at l (z _ (V.laws.infinity.1.2 _ hi))).symm.trans j)).2]
  exact t₀

end IU13B1.Motion

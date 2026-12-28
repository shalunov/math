import RelayTileDecide
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

theorem Reindex.tile_mix [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q R a) (m : Mounted s N₀ Y₀ U₀ S₀) (a₀ : V.mem a A)
    {d : Cross.Stage V P L T D₀ X Y γ'} {N' K' J' C' : V.obj}
    (o : Mounted d N' K' J' C')
    (r : preparedAt V P L A a Q X b N F) :
    ∃ q K, Bank13B2.Prefix V q γ' b ∧ advanced V P L A Q N (V.succ a) R Y q K F ∧
      ∃ τ, namesRows V A f X N τ ∧ successorRows w.pick.1.c d R a τ K := by
  obtain ⟨τ,n⟩ := name_rows w.pick.1.c X N
  obtain ⟨K,k₀,k₁⟩ := bounded_next w.pick.1.c o R a τ
  let C := fun u z => ∃ q, Bank13B2.Prefix V q γ' u ∧ V.atPair q γ' z ∧
    advanced V P L A Q N (V.succ a) R Y q K F
  obtain ⟨i,cc,l⟩ := patch_rows sys d r.1 (C := C) (fun _ e => w.tile_screen sys s m a₀ o r n k₀ k₁ e)
  obtain ⟨q,p₀,p₁,pr,qi⟩ := append_value d.it d.here ((d.left _).mp r.1).1 ((d.left _).mp r.1).2 cc
  have q₀ := (d.right _).mpr ⟨p₀,p₁⟩
  have hit : ∀ G, Generic (internalOrder d.it.orderOn) G → q ∈ G →
      current V P L A (V.succ a) R K F G ∧ agrees V Q N K G := by
    intro G g j
    have b₁ := g.weaker _ j _ ⟨p₀,((d.left _).mp r.1).1,(d.it.projections.restrict _ d.here _ _ p₀ pr).2.1⟩
    obtain ⟨t,t₁,z,eq,x,h,i',v⟩ := l (d.before g) ⟨b₁,r.1⟩
    have x₁ := step_return o g q₀ pr qi j t₁ v.1.1 h i' eq
    exact ⟨v.1.2.2.2 _ G g x₁,v.2 _ G g x₁⟩
  refine ⟨q,K,pr,⟨⟨q₀,k₀,?_,fun _ _ g a => (hit _ g a).1⟩,fun _ _ g a => (hit _ g a).2⟩,τ,n,k₁⟩
  intro w e
  obtain ⟨_,_,l,g,rfl⟩ := r.2.2.1 _ e
  exact ⟨_,_,l,cut_inside d.left d.right (fun _ k => (V.mem_succ _ _).mpr (.inl k)) _ g,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom

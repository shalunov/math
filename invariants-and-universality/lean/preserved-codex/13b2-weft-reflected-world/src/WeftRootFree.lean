import WeftRootUnion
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

theorem freely_lower (W : Stock V) (a : Triple W t) :
    ∃ B, Count V B ∧
      ∀ x y, V.mem x (C V) → ¬ V.mem x B → V.mem y (C V) →
      ∃ b k, Refines (tripleOrder W) (V.ordered b k) t ∧ V.atPair b x y := by
  obtain ⟨p,k,i,h,c,rfl⟩ := a
  obtain ⟨B,l,d⟩ := i.2.2.1
  refine ⟨B,l,?_⟩
  intro x y j u z
  have s : V.sub (V.singleton x) (C V) := by
    intro v b
    have e : v = x := ((V.laws.pair_spec _ _ _).mp b).elim id id
    exact e.symm ▸ j
  obtain ⟨q,r,_,f⟩ := extend_many i s (single_count V x) z
  exact ⟨q,k,lower_first (A := W) ⟨p,k,i,h,c,rfl⟩ r,
    f x ((V.laws.pair_spec _ _ _).mpr (.inl rfl)) (fun w => u ((d x).mpr w))⟩

theorem free_slot (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (g : Generic (internalOrder s.it.orderOn) G) (W : Stock (s.world g))
    (tab : DyadicTables T D₀ V.empty s.site (s.before g) W)
    (k : permitted V T V.empty (segment V G Q₀) t) :
    ∃ B, Count V B ∧
      ∀ x y, V.mem x (C V) → ¬ V.mem x B → V.mem y (C V) →
      ∃ v, permitted V T V.empty (segment V G Q₀) v ∧ rootLabel V Q₀ v x y ∧
        (tripleOrder W).below ((s.before g).name v) ((s.before g).name t) := by
  let e := checkInclusion s.site (s.before g)
  obtain ⟨j,_,l,_⟩ := zero_map s g
  obtain ⟨B,r,o⟩ := freely_lower W (tab.names _ k)
  have a := lift_bound j r
  rw [j.natural] at a
  refine ⟨j.j B,a,?_⟩
  intro x y h n w
  have nx : ¬(s.world g).mem (e.j x) B := fun q => n ((l x) ▸ (j.mem _ _).mpr q)
  obtain ⟨b,c,u,i⟩ := o _ _ (old_real e h) nx (old_real e w)
  obtain ⟨v,p,d⟩ := tab.full _ u.1
  refine ⟨v,p,(root_label s g _ _ _).mpr ⟨b,c,d,i⟩,?_⟩
  rw [d]
  exact u.2.2

end IU13B2.Dyadic.InternalTree.Loom

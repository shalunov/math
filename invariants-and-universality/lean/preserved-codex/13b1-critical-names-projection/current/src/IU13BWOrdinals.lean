import IU13BWRelation
import IU13BEmbLabels
import IU13BEmbLabelRead

/-! A literal pair of evaluated check names realizes the critical
ordinal and all smaller ordinals on the same internal relation. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}
open IU13B1.Large.Emb.Eval
variable {T U Y Z : (extension A g).obj}

variable {X J : (extension A g).obj} {Q a u : M.obj}

theorem filter_bounds (d : LabelOrder A b f D R) (tf : LabelFilter A g f T) :
    (extension A g).sub T (check A g D) ∧ ∃ p, (extension A g).mem p T := by
  constructor
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := (tf _).mp hz
    exact (old_iff A g _ _).mpr ((d.1 _).mpr ⟨_,g.valid p hp,rfl⟩)
  · obtain ⟨p,hp⟩ := g.nonempty
    exact ⟨_,(tf _).mpr ⟨p,hp,rfl⟩⟩

theorem checked_pair (d : LabelOrder A b f D R) (tf : LabelFilter A g f T)
    (tx : M.isTrans H) (n : M.isTrans N) (e : Elementary M H N j)
    (md : M.mem D H) (fd : M.app j D = D)
    (l : Labels M D L) (ml : M.mem L H) (p : M.atPair L a u)
    (v : Paired A g T H N j X Y J) :
    (extension A g).atPair J (check A g a) (check A g (M.app j a)) := by
  obtain ⟨s,r⟩ := filter_bounds A g d tf
  have z := e.checked tx n md ml l p
  rw [fd] at z
  exact (v.2.2.2.2.2.2 _ _).mpr
    ⟨u,Emb.edge_mem tx ml p,checked_val (base A g) ⟨L,l,p⟩ s r,checked_val (base A g) z s r⟩

theorem critical_pairs (d : LabelOrder A b f D R) (tf : LabelFilter A g f T)
    (tx : M.isTrans H) (n : M.isTrans N) (e : Elementary M H N j)
    (md : M.mem D H) (fd : M.app j D = D)
    (l : Labels M D L) (ml : M.mem L H) (p : M.atPair L κ u)
    (fix : ∀ i, M.mem i κ → M.app j i = i)
    (v : Paired A g T H N j X Y J) :
    (extension A g).atPair J (check A g κ) (check A g (M.app j κ)) ∧
    ∀ x, (extension A g).mem x (check A g κ) → (extension A g).atPair J x x := by
  refine ⟨checked_pair A g d tf tx n e md fd l ml p v,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := (old_members A g _ _).mp hx
  obtain ⟨_,t,_⟩ := (l _ _ p).1 _ hi
  have k := checked_pair A g d tf tx n e md fd l ml t v
  rwa [fix _ hi] at k

theorem sufficient_height (o : M.Ordinal θ) (d : M.mem δ θ) (L : M.obj) :
    ∃ t, M.Ordinal t ∧ M.mem θ t ∧ room M δ t ∧
      ∀ H, levels M t H → M.mem L (M.app H t) := by
  obtain ⟨a,r⟩ := rank_total M L
  have u : ∃ p, M.Ordinal p ∧ M.mem δ p ∧ M.sub a p ∧ M.mem θ p := by
    rcases ord_cases r.1 o with q|q|q
    · subst a
      exact ⟨_,next_ordinal o,below_top d,fun _ h => below_top h,at_top _ _⟩
    · exact ⟨_,next_ordinal o,below_top d,fun _ h => below_top (o.1 _ q _ h),at_top _ _⟩
    · exact ⟨a,r.1,r.1.1 _ q _ d,fun _ h => h,q⟩
  obtain ⟨p,op,dp,s,t⟩ := u
  obtain ⟨z,oz,pz,q⟩ := room.above op dp
  exact ⟨z,oz,oz.1 _ pz _ t,q,fun _ h =>
    r.upper oz h (fun _ k => oz.1 _ pz _ (s _ k))⟩

end IU13B1.SmallNames

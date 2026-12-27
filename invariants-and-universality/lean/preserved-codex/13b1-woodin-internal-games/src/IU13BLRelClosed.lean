import IU13BLRelSet
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {n X Y U V F H J A B D E R S i j s t a u v : M.obj}

theorem rel_closed {O : M.obj} (o : Closed M (M.succ n) X Y F H O)
    (tx : M.isTrans X) (ty : M.isTrans Y) (ma : M.mem A X) (mb : M.mem B Y)
    (u : codes M n A U) (v : codes M n B V) (f : codes M (M.succ n) X F)
    (h : codes M (M.succ n) Y H) :
    ∃ L, Closed M n A B U V L ∧ ∀ D E, M.atPair L D E ↔ Restricted M O n A B U V F H D E := by
  obtain ⟨L,l⟩ := rel_set O n A B U V F H
  refine ⟨L,⟨?_,?_,?_,?_⟩,l⟩
  · intro i j hi hj D E a
    apply (l _ _).mpr
    rcases a with ⟨d,e⟩|⟨d,e⟩
    · obtain ⟨R,r⟩ := Emb.atom_set f (below_top hi) (below_top hj) True
      obtain ⟨S,s⟩ := Emb.atom_set h (below_top hi) (below_top hj) True
      exact ⟨R,S,o.atoms _ _ (below_top hi) (below_top hj) _ _ (.inl ⟨r,s⟩),
        region_atom u f hi hj d r,region_atom v h hi hj e s⟩
    · obtain ⟨R,r⟩ := Emb.atom_set f (below_top hi) (below_top hj) False
      obtain ⟨S,s⟩ := Emb.atom_set h (below_top hi) (below_top hj) False
      exact ⟨R,S,o.atoms _ _ (below_top hi) (below_top hj) _ _ (.inr ⟨r,s⟩),
        region_atom u f hi hj d r,region_atom v h hi hj e s⟩
  · intro D E p P Q r s
    obtain ⟨a,b,g,d,e⟩ := (l _ _).mp p
    obtain ⟨c,y⟩ := Emb.difference M F a
    obtain ⟨k,z⟩ := Emb.difference M H b
    exact (l _ _).mpr ⟨c,k,o.neg _ _ g _ _ y z,d.neg r y,e.neg s z⟩
  · intro D E P Q p q R S r s
    obtain ⟨a,b,g,d,e⟩ := (l _ _).mp p
    obtain ⟨a',b',g',d',e'⟩ := (l _ _).mp q
    obtain ⟨c,y⟩ := Emb.intersection M a a'
    obtain ⟨k,z⟩ := Emb.intersection M b b'
    exact (l _ _).mpr ⟨c,k,o.conj _ _ _ _ g g' _ _ y z,d.inter d' r y,e.inter e' s z⟩
  · intro i hi D E p P Q r s
    obtain ⟨a,b,g,d,e⟩ := (l _ _).mp p
    obtain ⟨c,y⟩ := Emb.atom_set f (below_top hi) (at_top _ _) False
    obtain ⟨k,z⟩ := Emb.atom_set h (below_top hi) (at_top _ _) False
    have p' := o.atoms _ _ (below_top hi) (at_top _ _) _ _ (.inr ⟨y,z⟩)
    obtain ⟨a',y'⟩ := Emb.intersection M a c
    obtain ⟨b',z'⟩ := Emb.intersection M b k
    have p'' := o.conj _ _ _ _ g p' _ _ y' z'
    obtain ⟨c',j⟩ := project_set f (fun _ h => d.2.1 _ ((y' _).mp h).1) i
    obtain ⟨k',t⟩ := project_set h (fun _ h => e.2.1 _ ((z' _).mp h).1) i
    exact (l _ _).mpr ⟨c',k',o.some _ (below_top hi) _ _ p'' _ _ j t,
      d.projected u f tx ma hi r y y' j,e.projected v h ty mb hi s z z' t⟩

end IU13B1.Large.Lift

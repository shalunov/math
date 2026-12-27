import CrossAppend
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {P L T D Q R a p q x y b t u : M.obj} {G : Set M.obj}

theorem append_below (it : Iteration M P L T D) (ha : M.mem a M.omegaTwo)
    (hp : M.mem p P) (ep : early M p (M.succ a)) (hq : M.mem q P)
    (vx : Prefix M p a x) (vy : Prefix M q a y) (l : M.atPair L y x)
    (last : ∀ u, M.atPair p a u → ∃ v, M.atPair q a v ∧
      (v = u ∨ M.atPair D y (M.ordered a (M.ordered v u)))) : M.atPair L q p := by
  have o := ord_mem M.laws.omegaTwo_spec.1.1 ha
  have b := (it.order _ _ (prefix_condition it hq o vy) (prefix_condition it hp o vx)).mp l
  apply (it.order _ _ hq hp).mpr
  intro i w hw
  rcases (M.mem_succ _ _).mp (ep _ ⟨w,hw⟩) with h|rfl
  · obtain ⟨v,hv,k⟩ := b _ _ ((restrict_pair vx _ _).mpr ⟨hw,h⟩)
    refine ⟨v,((restrict_pair vy _ _).mp hv).1,k.imp id ?_⟩
    rintro ⟨z,u,r⟩
    exact ⟨_,(shorten vy (o.1 _ h)).mp u,r⟩
  obtain ⟨v,hv,k⟩ := last _ hw
  exact ⟨v,hv,k.imp id (fun r => ⟨_,vy,r⟩)⟩

def permitted (M : ZFCModel.{0}) (T a : M.obj) (G : Set M.obj) (v : M.obj) :=
  ∃ p ∈ G, M.atPair T p (M.ordered a v)

def linked (M : ZFCModel.{0}) (D a : M.obj) (G : Set M.obj) (v u : M.obj) :=
  v = u ∨ ∃ p ∈ G, M.atPair D p (M.ordered a (M.ordered v u))

/-- Local specification of the name tables in this particular prefix
extension. Completeness is up to evaluated name equality. -/
structure DyadicTables (T D a : M.obj) {S : IU11121.Forcing.Order M.toSets}
    (C₀ : Presentation S) (g : Generic S G) (A : Stock (extension C₀ g)) : Prop where
  names : ∀ v, permitted M T a G v → Triple A (g.name v)
  full : ∀ x, Triple A x → ∃ v, permitted M T a G v ∧ g.name v = x
  compares : ∀ v u, permitted M T a G v → permitted M T a G u →
    ((tripleOrder A).below (g.name v) (g.name u) ↔ linked M D a G v u)

theorem last_allowed (it : Iteration M P L T D) (ha : M.mem a M.omegaTwo)
    (c : Cut M P a Q) (g : Meets M P L G) (hp : p ∈ G) (h : M.atPair p a t) :
    permitted M T a (segment M G Q) t := by
  obtain ⟨x,_,l,rfl,k⟩ := ((it.conditions p).mp (g.inside _ hp)).2 _ _ h
  exact ⟨_,at_prefix it g ha c hp l,k⟩

theorem strengthen_t (it : Iteration M P L T D) (ha : M.mem a M.omegaTwo)
    (c : Cut M P a Q) (h : M.mem x Q) (k : M.mem y Q) (l : M.atPair L y x)
    (r : M.atPair T x (M.ordered a t)) : M.atPair T y (M.ordered a t) :=
  it.strengthen _ _ _ _ ha ((c _).mp h).1 ((c _).mp k).1
    ((c _).mp h).2 ((c _).mp k).2 l r

def Persist (M : ZFCModel.{0}) (Q L D a : M.obj) :=
  ∀ v u x y, M.mem x Q → M.mem y Q → M.atPair L y x →
    M.atPair D x (M.ordered a (M.ordered v u)) → M.atPair D y (M.ordered a (M.ordered v u))

end IU13B2.Dyadic.Cross

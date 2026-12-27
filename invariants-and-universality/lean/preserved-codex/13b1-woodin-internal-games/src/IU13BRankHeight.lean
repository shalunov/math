import IU13BRankLine

/-! The intrinsic ordinal height relation on a real tree. A certificate
labels positions by ordinals. A position with label alpha must have a
child with label beta for every beta in alpha. This definition is
first-order and will be proved to give the ordinal rank recursion. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
namespace Height
variable {G O Q r l p z : M.obj}

def present (M : ZFCModel.{u}) (d x s : M.obj) :=
  ∃ i, M.atPair d s i ∧ M.mem i x

def child (M : ZFCModel.{u}) (o s v : M.obj) :=
  ∃ n m, M.mem n o ∧ m = M.succ n ∧ M.Map s n o ∧ M.Map v m o ∧ M.sub s v

def certificate (M : ZFCModel.{u}) (o d x R : M.obj) :=
  ∀ s α, M.atPair R s α → present M d x s ∧
    ∀ β, M.mem β α → ∃ v, child M o s v ∧ M.atPair R v β

def high (M : ZFCModel.{u}) (o d x s α : M.obj) :=
  ∃ R, certificate M o d x R ∧ M.atPair R s α

theorem dHigh (M : ZFCModel.{u}) (o d x s α : Nat) :
    M.D (fun u => high M (u o) (u d) (u x) (u s) (u α)) := by
  unfold high certificate present child
  sets16410

theorem high.node (h : high M M.omega d x s α) : present M d x s := by
  obtain ⟨_,a,b⟩ := h
  exact (a _ _ b).1

theorem high.next (h : high M M.omega d x s α) (k : M.mem β α) :
    ∃ v, child M M.omega s v ∧ high M M.omega d x v β := by
  obtain ⟨R,a,b⟩ := h
  obtain ⟨v,p,u⟩ := (a _ _ b).2 _ k
  exact ⟨v,p,R,a,u⟩

theorem domain {o : M.obj} (h : M.Map s i o) (k : M.Map s j o) : i = j :=
  M.laws.ext _ _ fun _ => ⟨fun u => (pair_domain k (h.2 _ u).2).1,
    fun u => (pair_domain h (k.2 _ u).2).1⟩

theorem child.info (p : child M M.omega s v) (h : M.Map s n M.omega) :
    M.Map v (M.succ n) M.omega ∧ M.sub s v := by
  obtain ⟨i,_,_,rfl,g,u,b⟩ := p
  have eq := domain g h
  subst i
  exact ⟨u,b⟩

theorem high.build (w : words M F) (m : M.Map d F M.omega)
    (hα : M.mem α M.omegaOne) (node : present M d x s)
    (children : ∀ β, M.mem β α → ∃ v, child M M.omega s v ∧ high M M.omega d x v β) :
    high M M.omega d x s α := by
  obtain ⟨R,h⟩ := M.relate F M.omegaOne (push M.omega (push d (push x (push s (M.env α)))))
    (fun u => high M (u 2) (u 3) (u 4) (u 0) (u 1) ∨ (u 0 = u 5 ∧ u 1 = u 6))
    (by apply ZFCModel.D.either; · apply dHigh
        int16410)
  change M.Rel F M.omegaOne R (fun v β =>
    high M M.omega d x v β ∨ (v = s ∧ β = α)) at h
  have hs : M.mem s F := by obtain ⟨_,p,_⟩ := node; exact (pair_domain m p).1
  refine ⟨R,?_,(h.2 _ _ hs hα).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro v β p
  obtain ⟨_,_,hv,hβ,e⟩ := h.1 _ p
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  have a : present M d x v ∧
      ∀ γ, M.mem γ β → ∃ z, child M M.omega v z ∧ high M M.omega d x z γ := by
    rcases (h.2 _ _ hv hβ).mp p with k|⟨rfl,rfl⟩
    · exact ⟨k.node,fun _ u => k.next u⟩
    · exact ⟨node,children⟩
  refine ⟨a.1,?_⟩
  intro γ g
  obtain ⟨z,l,r⟩ := a.2 _ g
  obtain ⟨n,hn,u⟩ := (w _).mp hv
  have hz := (w _).mpr ⟨_,M.laws.infinity.1.2 _ hn,(l.info u).1⟩
  exact ⟨z,l,(h.2 _ _ hz ((first M).1.1.1 _ hβ _ g)).mpr (.inl r)⟩

theorem high.lower (w : words M F) (m : M.Map d F M.omega)
    (hα : M.mem α M.omegaOne) (h : high M M.omega d x s α) (l : M.mem β α) :
    high M M.omega d x s β :=
  high.build w m ((first M).1.1.1 _ hα _ l) h.node
    (fun _ e => h.next ((first M).1.1.2.1 _ hα _ l _ e))

theorem high.succ (w : words M F) (m : M.Map d F M.omega)
    (hα : M.mem (M.succ α) M.omegaOne) (node : present M d x s) :
    high M M.omega d x s (M.succ α) ↔
      ∃ v, child M M.omega s v ∧ high M M.omega d x v α := by
  have z := (M.mem_succ α α).mpr (.inr rfl)
  refine ⟨fun h => h.next z,?_⟩
  rintro ⟨v,p,k⟩
  apply high.build w m hα node
  intro β q
  refine ⟨v,p,?_⟩
  rcases (M.mem_succ _ _).mp q with l|rfl
  · exact k.lower w m ((first M).1.1.1 _ hα _ z) l
  · exact k

end Height
end IU13B.ModelBT.Wadge.Rank

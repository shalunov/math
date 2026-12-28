import IU1712PowerBound
/-! Every roster comparison also applies to all bounded winning name families of the public formalization. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2700000
noncomputable section
universe u
namespace IU1712.Join
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code
variable {N L X Y Z D H K I E F T x y z a b : ZFSet.{u}} {m : Arrow}

open Cardinal Order EastonGround EastonBV SparseSpectrum MixedBV
variable {P : Type u} [Preorder P] {S : Stage P} {G : Set S.forcing.Conditions}
variable {J : Type u} {r t : Cardinal.{u}}

theorem oneOrd : OnePoint (ord (1 : Cardinal.{u}).ord) := by
  have s : Subsingleton (1 : Cardinal.{u}).ord.ToType :=
    le_one_iff_subsingleton.mp (mk_ord_toType _).le
  have a : Nonempty (1 : Cardinal.{u}).ord.ToType :=
    mk_ne_zero_iff.mp ((mk_ord_toType _).trans_ne one_ne_zero)
  obtain ⟨i⟩ := a
  refine ⟨_,listed _ i,?_⟩
  intro y hy
  obtain ⟨j,rfl⟩ := (ordSlots _).onto _ hy
  exact congrArg (atOrd _) (s.elim j i)

theorem weigh {J' : Type u} (s : Slots J I) (t : Slots J' T) (h : Below N I T) :
    #J ≤ #J' := by
  obtain ⟨F,_,e⟩ := h
  have aux (i : J) : ∃ j : J', pair (s.key i) (t.key j) ∈ F := by
    obtain ⟨y,hy,p⟩ := maps e.1 (s.mem i)
    obtain ⟨j,rfl⟩ := t.onto _ hy
    exact ⟨j,p⟩
  choose f k using aux
  apply mk_le_of_injective (f := f)
  intro i j eq
  exact s.inj (e.2 _ _ _ (show pair (s.key i) (t.key (f j)) ∈ F from eq ▸ k i) (k j))

theorem weightOne (B : FiniteFrame N) (hi : I ∈ N) (ht : ord (1 : Cardinal.{u}).ord ∈ N)
    (s : Slots J I) : Below N (ord (1 : Cardinal.{u}).ord) I ↔ 1 ≤ #J := by
  constructor
  · intro e
    simpa only [mk_ord_toType] using weigh (ordSlots _) s e
  · intro le
    obtain ⟨j⟩ := mk_ne_zero_iff.mp (Cardinal.one_le_iff_ne_zero.mp le)
    exact tiny B oneOrd ht hi ⟨_,s.mem j,rfl⟩

theorem weightNext (U : Space N) (cards : Cardinals N) (hi : I ∈ N)
    (ht : ord (succ r).ord ∈ N) (next : Next N (ord r.ord) (ord (succ r).ord))
    (s : Slots J I) : Below N (ord (succ r).ord) I ↔ succ r ≤ #J := by
  constructor
  · intro e
    simpa only [mk_ord_toType] using weigh (ordSlots _) s e
  · intro le
    apply (dichotomy U cards hi ht next).resolve_left
    intro e
    have low : #J ≤ r := by simpa only [mk_ord_toType] using weigh s (ordSlots _) e
    exact (lt_succ r).not_ge (le.trans low)

variable {M : ZFSet.{u}} {Q : InternalForcing M} {A : Set Q.Conditions}
    (b : GroundZF M) (g : Generic Q A)

def Named (b : GroundZF M) (A : Set Q.Conditions) (m : Arrow) (l i : Relative.Code Q) : Prop :=
  ∃ f a : Relative.Code Q, f.get A ∈ (Relative.Code.winning b (kind m) l i a).get A

include g in
theorem namedIff (m : Arrow) (l i : Relative.Code Q) :
    Named b A m l i ↔ PublicCover m (extension Q A) (l.get A) (i.get A) := by
  constructor
  · rintro ⟨f,a,h⟩
    exact ⟨_,(Relative.Code.all_families b (kind m) l i g _).mpr ⟨a,h⟩⟩
  · rintro ⟨F,hf,h⟩
    obtain ⟨f,rfl⟩ := code_exists hf
    exact ⟨f,(Relative.Code.all_families b (kind m) l i g _).mp ⟨hf,h⟩⟩

include g in
theorem namedRoster (ac : OrdinalChoice M) (fr : FiniteFrame (extension Q A))
    (m : Arrow) (hl : L ∈ M) (i : Relative.Code Q) :
    Named b A m (Relative.Code.old b Q hl) i ↔
      Code.RosterCovers m (extension Q A) omega L (i.get A) := by
  rw [namedIff b g,Relative.Code.old_get b hl g]
  exact genericFamilies b g ac fr m hl (i.mem A)

end IU1712.Join
end

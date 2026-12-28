import NativeFragment1634
import DefRecursion16410

/-! Ordinary check names using the actual greatest condition of each
order. Charts are internal sets of pairs. All recursions use the ground
Foundation scheme, including on externally ill-founded domains. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.ZFCModel IU11121.Forcing
variable {V : ZFCModel.{0}}

def Chart (V : ZFCModel.{0}) (o H : V.obj) :=
  ∀ x u, V.atPair H x u →
    (∀ y, V.mem y x → ∃ v, V.atPair H y v) ∧
    ∀ t, V.mem t u ↔ ∃ y v, V.mem y x ∧ V.atPair H y v ∧ t = V.ordered v o

def Checks (V : ZFCModel.{0}) (o x u : V.obj) := ∃ H, Chart V o H ∧ V.atPair H x u

variable {X : Type} {C : V.Ctx X} {f a b : X → V.obj}
theorem chartDP (o : V.obj) (h : DF C f) : DP C (fun t => Chart V o (f t)) := by
  apply DP.every
  apply DP.every
  apply DP.imp (DP.atPair h.up.up (DF.here _).up (DF.here _))
  apply DP.both
  · apply DP.every
    apply DP.imp
    · slots1634
    apply DP.some
    exact DP.atPair h.up.up.up.up (DF.here _).up (DF.here _)
  · apply DP.every
    apply DP.iff
    · slots1634
    apply DP.some
    apply DP.some
    apply DP.both
    · slots1634
    apply DP.both (DP.atPair h.up.up.up.up.up (DF.here _).up (DF.here _))
    slots1634

theorem checksDP (o : V.obj) (i : DF C a) (j : DF C b) :
    DP C (fun t => Checks V o (a t) (b t)) := by
  apply DP.some
  exact (chartDP o (DF.here _)).both (DP.atPair (DF.here _) i.up j.up)

variable {o x y u v H : V.obj}
theorem all_induction (R : V.obj → Prop) (d : DP (singleC V) R)
    (step : ∀ x, (∀ y, V.mem y x → R y) → R x) (x : V.obj) : R x := by
  obtain ⟨_,tr,h⟩ := IU16410.CohenRealization.ground_transitive_cover V x
  exact IU16410.Construct.induct R d tr (fun a _ => step a) x h

theorem check_unique (h : Checks V o x u) (k : Checks V o x v) : u = v := by
  let R := fun t => ∀ a b, Checks V o t a → Checks V o t b → a = b
  have d : DP (singleC V) R := by
    apply DP.every
    apply DP.every
    apply DP.imp (checksDP o (DF.input _).up.up (DF.here _).up)
    apply DP.imp (checksDP o (DF.input _).up.up (DF.here _))
    slots1634
  suffices ∀ i, R i from this x u v h k
  apply all_induction R d
  intro i ih
  have sub {a b} (m : Checks V o i a) (n : Checks V o i b) : V.sub a b := by
    obtain ⟨F,f,w⟩ := m
    obtain ⟨J,j,l⟩ := n
    intro z hz
    obtain ⟨y,t,hy,r,rfl⟩ := ((f _ _ w).2 _).mp hz
    obtain ⟨s,p⟩ := (j _ _ l).1 y hy
    have e := ih y hy t s ⟨F,f,r⟩ ⟨J,j,p⟩
    exact ((j _ _ l).2 _).mpr ⟨y,t,hy,e.symm ▸ p,rfl⟩
  exact fun _ _ m n => V.laws.ext _ _ fun z => ⟨sub m n z,sub n m z⟩

theorem check_exists (o x : V.obj) : ∃ u, Checks V o x u := by
  let R := fun t => ∃ u, Checks V o t u
  apply all_induction R (by apply DP.some; exact checksDP o (DF.input _).up (DF.here _)) _ x
  intro i ih
  by_cases known : R i
  · exact known
  let F := fun y J => Chart V o J ∧ ∃ v, V.atPair J y v
  have d : Bin V F := by
    apply DP.both (chartDP o (DF.here _))
    apply DP.some
    slots1634
  obtain ⟨S,s⟩ := collect i d
  obtain ⟨B,b⟩ := V.defineSet S (Chart V o) (chartDP o (DF.input V))
  let L := V.sUnion B
  have add (J) (hj : V.mem J B) : V.sub J L := fun z hz =>
    (V.laws.union_spec _ _).mpr ⟨J,hj,hz⟩
  have haveChild (y) (hy : V.mem y i) : ∃ v, V.atPair L y v ∧ Checks V o y v := by
    obtain ⟨v,J,j,t⟩ := ih y hy
    obtain ⟨K,hK,k,w,r⟩ := s y hy ⟨J,j,v,t⟩
    exact ⟨w,add K ((b _).mpr ⟨hK,k⟩) _ r,K,k,r⟩
  have certified {y v} (p : V.atPair L y v) : Checks V o y v := by
    obtain ⟨J,hJ,m⟩ := (V.laws.union_spec _ _).mp p
    exact ⟨J,((b _).mp hJ).2,m⟩
  let edge := fun y t => ∃ v, Checks V o y v ∧ t = V.ordered v o
  have e : Bin V edge := by
    apply DP.some
    apply DP.both (checksDP o (DF.here _).up.up (DF.here _))
    slots1634
  obtain ⟨w,hw⟩ := IU16410.Construct.replace (A:=i) edge e (by
    intro y hy
    obtain ⟨v,t⟩ := ih y hy
    refine ⟨_,⟨v,t,rfl⟩,?_⟩
    rintro _ ⟨z,m,rfl⟩
    rw [check_unique m t])
  let a := V.ordered i w
  let H := V.sUnion (V.pair L (V.singleton a))
  have get (z) : V.mem z H ↔ V.mem z L ∨ z = a := by
    constructor
    · intro hz
      obtain ⟨t,ht,k⟩ := (V.laws.union_spec _ _).mp hz
      rcases (V.laws.pair_spec _ _ _).mp ht with rfl|rfl
      · exact .inl k
      · exact .inr (((V.laws.pair_spec _ _ _).mp k).elim id id)
    · rintro (h|rfl)
      · exact (V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),h⟩
      · exact (V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),
          (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
  have sub : V.sub L H := fun z hz => (get z).mpr (.inl hz)
  have below {y v} (h : V.atPair H y v) (hy : V.mem y i) : Checks V o y v := by
    rcases (get _).mp h with q|q
    · exact certified q
    · obtain ⟨rfl,_⟩ := ordered_inj (M:=V) q
      exact (IU16410.not_self V _ hy).elim
  refine ⟨w,H,?_,(get _).mpr (Or.inr rfl)⟩
  intro z t m
  rcases (get _).mp m with q|q
  · obtain ⟨J,hJ,r⟩ := (V.laws.union_spec _ _).mp q
    have ch := ((b _).mp hJ).2
    have base := ch _ _ r
    refine ⟨fun y hy => ?_,fun s => ?_⟩
    · obtain ⟨v,vh⟩ := base.1 y hy
      exact ⟨v,sub _ (add J hJ _ vh)⟩
    rw [base.2]
    constructor
    · rintro ⟨y,v,hy,n,p⟩
      exact ⟨y,v,hy,sub _ (add J hJ _ n),p⟩
    · rintro ⟨y,v,hy,n,p⟩
      obtain ⟨u,nu⟩ := base.1 y hy
      have ucheck : Checks V o y u := ⟨J,ch,nu⟩
      rcases (get _).mp n with old|new
      · exact ⟨y,v,hy,(check_unique ucheck (certified old)) ▸ nu,p⟩
      have eq : y = i := (ordered_inj (M:=V) new).1
      exact (known ⟨u,eq ▸ ucheck⟩).elim
  · obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) q
    refine ⟨fun y hy => ?_,fun s => ?_⟩
    · obtain ⟨v,vh,_⟩ := haveChild y hy
      exact ⟨v,sub _ vh⟩
    rw [hw]
    constructor
    · rintro ⟨y,hy,v,cv,e⟩
      obtain ⟨u,hu,cu⟩ := haveChild y hy
      exact ⟨y,v,hy,sub _ ((check_unique cu cv) ▸ hu),e⟩
    · rintro ⟨y,v,hy,n,e⟩
      exact ⟨y,hy,v,below n hy,e⟩

end IU1634.Native

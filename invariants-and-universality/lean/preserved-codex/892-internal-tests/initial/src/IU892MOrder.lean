import IU892MChoice

/-! Ordered interpretation of the quantifiers. Monotonicity is proved by
internal induction on a formula witnessing a disagreement at level i.
The model's n may be nonstandard. No change of quantifier order is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

variable {a b c q w x i j n P A B T U : M}

abbrev plug (x : M) : Env M := Sum.elim id (fun _ => x)

theorem Omega.induct (Z : ZF M) (hw : Omega w) (R : Env M → Prop) (hR : D R)
    (base : ∀ e, EmptySet e → R (plug e))
    (step : ∀ i j, i ∈ₘ w → Succ j i → R (plug i) → R (plug j)) :
    ∀ i, i ∈ₘ w → R (plug i) := by
  obtain ⟨s,hs⟩ := Z.cut w R hR
  have hind : InductiveSet s := by
    obtain ⟨z,hz,hzw⟩ := hw.1.1
    refine ⟨⟨z,hz,(hs z).mpr ⟨hzw,base z hz⟩⟩,?_⟩
    intro i j h hji
    obtain ⟨hi,he⟩ := (hs i).mp h
    exact (hs j).mpr ⟨hw.1.2 i j hi hji,step i j hi hji he⟩
  exact fun i hi => ((hs i).mp (hw.2 s hind i hi)).2

def TransSet (n : M) := ∀ i, i ∈ₘ n → Sub i n

theorem Omega.transitive (Z : ZF M) (hw : Omega w) (hn : n ∈ₘ w) : TransSet n := by
  refine hw.induct Z (fun e => TransSet (e arg)) ?_ ?_ ?_ n hn
  · unfold TransSet
    apply D.all; apply D.imp; apply D.atom; apply D.sub
  · exact fun _ h i hi => (h i hi).elim
  · intro i j _ hs ht a ha b hb
    rcases (hs a).mp ha with h | rfl
    · exact (hs b).mpr (.inl (ht _ h _ hb))
    · exact (hs b).mpr (.inl hb)

theorem Small.down (h : Small q a c w) (hle : Sub b a) : Small q b c w := by
  rcases h with ⟨hq,ha,f,hf,hnow,hcov⟩ | ⟨hq,ha,h⟩
  · exact .inl ⟨hq,fun i hi => ha i (hle i hi),f,hf,hnow,fun i hi => hcov i (hle i hi)⟩
  · refine .inr ⟨hq,fun i hi => ha i (hle i hi),fun d hd hp => ?_⟩
    obtain ⟨u,o,hu,hau,ho,hr⟩ := h d hd hp
    exact ⟨u,o,hu,fun i hi => hau i (hle i hi),ho,hr⟩

theorem ZF.miss (Z : ZF M) (T x i c : M) : ∃ b, Miss b T x i c :=
  Z.cut c (fun e => ¬ ∃ z, Child z (e (param x)) (e (param i)) (e arg) (e (param c)) ∧
    z ∈ₘ e (param T)) (by
      apply D.neg; apply D.ex; apply D.conj; apply D.Child; apply D.atom)

theorem Step.mono (Z : ZF M) (h : Step P T x i c w)
    (hm : ∀ y z, Child z x i y c → z ∈ₘ T → z ∈ₘ U) : Step P U x i c w := by
  obtain ⟨q,a,hq,ha,hs⟩ := h
  obtain ⟨b,hb⟩ := Z.miss U x i c
  refine ⟨q,b,hq,hb,hs.down ?_⟩
  intro y hy
  obtain ⟨hc,hn⟩ := (hb y).mp hy
  refine (ha y).mpr ⟨hc,?_⟩
  rintro ⟨z,hz,he⟩
  exact hn ⟨z,hz,hm y z hz he⟩

def DiffLevel (T U i c : M) := ∃ x, MapTo x i c ∧ x ∈ₘ T ∧ ¬ x ∈ₘ U

theorem D.DiffLevel {α : Type*} (T U i c : α) :
    D fun v : α → M => DiffLevel (v T) (v U) (v i) (v c) := by
  unfold IU.SmallTests.DiffLevel
  apply D.ex; apply D.conj; apply D.MapTo; apply D.conj; apply D.atom; apply D.neg; apply D.atom

theorem DiffLevel.next (Z : ZF M) (ht : Tower P T n c w) (hu : Tower P U n c w)
    (hi : i ∈ₘ n) (hj : Succ j i) (h : DiffLevel T U i c) : DiffLevel T U j c := by
  obtain ⟨x,hx,hxt,hxu⟩ := h
  by_contra hn
  apply hxu
  apply (hu i x hi hx).mpr
  apply ((ht i x hi hx).mp hxt).mono Z
  rintro y z ⟨k,hk,hz,_⟩ hzt
  have e : k = j := Z.ext (fun a => (hk a).trans (hj a).symm)
  subst k
  by_contra he
  exact hn ⟨z,hz,hzt,he⟩

theorem EmptySet.map (h : EmptySet x) (b : M) : MapTo x x b :=
  ⟨⟨fun p hp => (h p hp).elim,fun i hi => (h i hi).elim,
    fun _ _ _ ⟨p,_,hp⟩ => (h p hp).elim⟩,fun _ _ ⟨p,_,hp⟩ => (h p hp).elim⟩

theorem Tower.root_mono (Z : ZF M) (hw : Omega w) (hn : n ∈ₘ w)
    (ht : Tower P T n c w) (hu : Tower P U n c w)
    (h : ∀ x, MapTo x n c → x ∈ₘ T → x ∈ₘ U) {z : M} (hz : EmptySet z)
    (hzt : z ∈ₘ T) : z ∈ₘ U := by
  by_contra hzu
  let R : Env M → Prop := fun e => (e arg ∈ₘ e (param n) ∨ e arg = e (param n)) →
    DiffLevel (e (param T)) (e (param U)) (e arg) (e (param c))
  have dR : D R := by
    unfold R
    apply D.imp; apply D.disj; apply D.atom; apply D.eq; apply D.DiffLevel
  have H : ∀ i, i ∈ₘ w → R (plug i) := by
    apply hw.induct Z R dR
    · intro i hi _
      have e := Z.uniqEmpty hi hz
      subst i
      exact ⟨z,hz.map c,hzt,hzu⟩
    · intro i j _ hj ih hbound
      have hin : i ∈ₘ n := by
        have hij := (hj i).mpr (.inr rfl)
        change j ∈ₘ n ∨ j = n at hbound
        rcases hbound with hm | rfl
        · exact hw.transitive Z hn j hm i hij
        · exact hij
      exact DiffLevel.next Z ht hu hin hj (ih (.inl hin))
  obtain ⟨x,hx,hxt,hxu⟩ := H n hn (.inr rfl)
  exact hxu (h x hx hxt)

theorem Large.mono (Z : ZF M) (hw : Omega w) (hn : n ∈ₘ w) (ha : Large P n A c w)
    (hu : Tower P U n c w) (hu' : ∀ x, MapTo x n c → (x ∈ₘ U ↔ x ∈ₘ B))
    (h : ∀ x, MapTo x n c → x ∈ₘ A → x ∈ₘ B) : Large P n B c w := by
  obtain ⟨T,ht,⟨z,hz,hzt⟩,ht'⟩ := ha
  exact ⟨U,hu,⟨z,hz,ht.root_mono Z hw hn hu (fun x hx e =>
    (hu' x hx).mpr (h x hx ((ht' x hx).mp e))) hz hzt⟩,hu'⟩

theorem large_empty (Z : ZF M) (hn : EmptySet n) :
    Large P n A c w ↔ n ∈ₘ A := by
  constructor
  · rintro ⟨T,_,⟨z,hz,hzt⟩,he⟩
    have e := Z.uniqEmpty hz hn
    subst z
    exact (he n (hn.map c)).mp hzt
  · exact fun ha => ⟨A,fun i _ hi => (hn i hi).elim,⟨n,hn,ha⟩,fun _ _ => Iff.rfl⟩

theorem secondArm_empty (Z : ZF M) (hw : Omega w) (hn : EmptySet n)
    (hh : PowerOf x n c) (t P : M) : SecondArm P n t x c w := by
  intro u _ hu hav _
  obtain ⟨r,hr⟩ := hu.total ((hh n).mpr (hn.map c))
  obtain ⟨s,hs⟩ := Z.sing r
  have hsc : Sub s c := by
    intro i hi
    have e := (hs i).mp hi
    exact e.symm ▸ hu.range hr
  obtain ⟨z,_,hz⟩ := hw.1.1
  obtain ⟨f,hf,_⟩ := Z.makeMap s w (fun e => e sndV = e (par z)) (by apply D.eq)
    (fun _ _ => ⟨z,⟨hz,rfl⟩,fun _ h => h.2⟩)
  have hcnt : CountableIn s w :=
    ⟨f,hf,fun i j _ hi hj =>
      ((hs i).mp (hf.1.domain hi)).trans ((hs j).mp (hf.1.domain hj)).symm⟩
  obtain ⟨a,ha,h⟩ := hav s hsc hcnt
  obtain ⟨v,hv,hvs⟩ := (h n (hn.map c)).mp ((large_empty Z hn).mp ha)
  exact (hvs ((hs v).mpr (hu.single hv hr))).elim

#check Tower.root_mono
#check secondArm_empty
#print axioms Tower.root_mono
#print axioms secondArm_empty
end IU.SmallTests

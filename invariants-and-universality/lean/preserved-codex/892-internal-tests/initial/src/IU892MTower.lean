import IU892MOrder

/-! Existence and exact order of internal finite prefix evaluations.
The recursion is carried out by formula induction in ZF. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

variable {i j k n f c w P T U A B : M}

theorem ZF.irrefl (Z : ZF M) (i : M) : ¬ i ∈ₘ i := by
  intro h
  obtain ⟨s,hs⟩ := Z.sing i
  have hi := (hs i).mpr rfl
  obtain ⟨x,hx,hmin⟩ := Z.foundation s ⟨i,hi⟩
  have he := (hs x).mp hx
  subst x
  exact hmin i h hi

theorem Graph.dom_eq (Z : ZF M) (hi : Graph f i) (hj : Graph f j) : i = j := by
  apply Z.ext
  intro x
  constructor
  · intro h
    obtain ⟨y,hy⟩ := hi.2.1 x h
    exact hj.domain hy
  · intro h
    obtain ⟨y,hy⟩ := hj.2.1 x h
    exact hi.domain hy

def LastStep (B P A i c w : M) : Prop :=
  ∀ x, MapTo x i c → (x ∈ₘ B ↔ Step P A x i c w)

theorem ZF.lastStep (Z : ZF M) (P A i c w : M) : ∃ B, LastStep B P A i c w := by
  obtain ⟨d,hd⟩ := Z.maps i c
  obtain ⟨B,hB⟩ := Z.cut d (fun e => Step (e (param P)) (e (param A))
    (e arg) (e (param i)) (e (param c)) (e (param w))) (by apply D.Step)
  exact ⟨B,fun x hx => (hB x).trans ⟨And.right,fun h => ⟨(hd x).mpr hx,h⟩⟩⟩

def Ends (T A n c : M) : Prop := ∀ x, MapTo x n c → (x ∈ₘ T ↔ x ∈ₘ A)

theorem D.Ends {α : Type*} (T A n c : α) : D fun v : α → M =>
    Ends (v T) (v A) (v n) (v c) := by
  unfold IU.SmallTests.Ends
  apply D.all; apply D.imp; apply D.MapTo; apply D.iff; apply D.atom; apply D.atom

theorem Step.congr (Z : ZF M) (hs : Succ j i) (h : Ends T U j c) (x : M) :
    Step P T x i c w ↔ Step P U x i c w := by
  have hem (y z : M) (hz : Child z x i y c) : z ∈ₘ T ↔ z ∈ₘ U := by
    obtain ⟨k,hk,hc,_⟩ := hz
    have e : k = j := Z.ext fun a => (hk a).trans (hs a).symm
    subst k
    exact h z hc
  exact ⟨fun g => g.mono Z (fun y z hz => (hem y z hz).mp),
    fun g => g.mono Z (fun y z hz => (hem y z hz).mpr)⟩

theorem Tower.extend (Z : ZF M) (hi : TransSet i) (hj : Succ j i) (ht : Tower P T i c w)
    (he : Ends T B i c) (hb : LastStep B P A i c w) :
    ∃ U, Tower P U j c w ∧ Ends U A j c ∧ ∀ x, EmptySet x → (x ∈ₘ U ↔ x ∈ₘ T) := by
  obtain ⟨s,hs⟩ := Z.join T A
  obtain ⟨V,hV⟩ := Z.cut s (fun e =>
    (MapTo (e arg) (e (param j)) (e (param c)) ∧ e arg ∈ₘ e (param A)) ∨
    ((¬ MapTo (e arg) (e (param j)) (e (param c))) ∧ e arg ∈ₘ e (param T))) (by
      apply D.disj; apply D.conj; apply D.MapTo; apply D.atom
      apply D.conj; apply D.neg; apply D.MapTo; apply D.atom)
  change ∀ x, x ∈ₘ V ↔ x ∈ₘ s ∧ ((MapTo x j c ∧ x ∈ₘ A) ∨ (¬ MapTo x j c ∧ x ∈ₘ T)) at hV
  have top : Ends V A j c := by
    intro x hx
    refine (hV x).trans ⟨?_,fun ha => ⟨(hs x).mpr (.inr ha),.inl ⟨hx,ha⟩⟩⟩
    rintro ⟨_,⟨_,ha⟩|⟨hn,_⟩⟩
    · exact ha
    · exact (hn hx).elim
  have old (k : M) (hk : ¬ i ∈ₘ k) : Ends V T k c := by
    intro x hx
    have bad (h : MapTo x j c) : False := by
      have e := h.1.dom_eq Z hx.1
      exact hk (e ▸ (hj i).mpr (.inr rfl))
    refine (hV x).trans ⟨?_,fun h => ⟨(hs x).mpr (.inl h),.inr ⟨bad,h⟩⟩⟩
    rintro ⟨_,⟨h,_⟩|⟨_,h⟩⟩
    · exact (bad h).elim
    · exact h
  refine ⟨V,?_,top,fun z hz => old z (hz i) z (hz.map c)⟩
  intro k x hk hx
  rcases (hj k).mp hk with hki | rfl
  · have no (h : i ∈ₘ k) : False := Z.irrefl i (hi k hki i h)
    obtain ⟨l,hl⟩ := Z.succ k
    have il (h : i ∈ₘ l) : False := by
      rcases (hl i).mp h with h' | e
      · exact no h'
      · exact Z.irrefl i (e ▸ hki)
    exact (old k no x hx).trans ((ht k x hki hx).trans (Step.congr Z hl (old l il) x).symm)
  · exact (old _ (Z.irrefl _) x hx).trans ((he x hx).trans
      ((hb x hx).trans (Step.congr Z hj top x).symm))

theorem tower_exists (Z : ZF M) (hw : Omega w) (hn : n ∈ₘ w) (P A c : M) :
    ∃ T, Tower P T n c w ∧ Ends T A n c := by
  let R : Env M → Prop := fun e => ∀ a, ∃ t,
    Tower (e (param P)) t (e arg) (e (param c)) (e (param w)) ∧ Ends t a (e arg) (e (param c))
  have hR : D R := by
    unfold R
    apply D.all; apply D.ex; apply D.conj; apply D.Tower; apply D.Ends
  refine hw.induct Z R hR ?_ ?_ n hn A
  · intro e he a
    exact ⟨a,fun i _ hi => (he i hi).elim,fun _ _ => Iff.rfl⟩
  · intro i j hi hj ih a
    obtain ⟨b,hb⟩ := Z.lastStep P a i c w
    obtain ⟨t,ht,he⟩ := ih b
    obtain ⟨u,hu,hu',_⟩ := Tower.extend Z (hw.transitive Z hi) hj ht he hb
    exact ⟨u,hu,hu'⟩

theorem large_mono (Z : ZF M) (hw : Omega w) (hn : n ∈ₘ w) (ha : Large P n A c w)
    (h : ∀ x, MapTo x n c → x ∈ₘ A → x ∈ₘ B) : Large P n B c w := by
  obtain ⟨u,hu,he⟩ := tower_exists Z hw hn P B c
  exact ha.mono Z hw hn hu he h

theorem large_succ (Z : ZF M) (hw : Omega w) (hi : i ∈ₘ w) (hj : Succ j i)
    (hb : LastStep B P A i c w) : Large P j A c w ↔ Large P i B c w := by
  constructor
  · rintro ⟨u,hu,⟨z,hz,hzu⟩,he⟩
    refine ⟨u,fun k x hk => hu k x ((hj k).mpr (.inl hk)),⟨z,hz,hzu⟩,fun x hx => ?_⟩
    exact (hu i x ((hj i).mpr (.inr rfl)) hx).trans
      ((Step.congr Z hj he x).trans (hb x hx).symm)
  · rintro ⟨t,ht,⟨z,hz,hzt⟩,he⟩
    obtain ⟨u,hu,hu',h⟩ := ht.extend Z (hw.transitive Z hi) hj he hb
    exact ⟨u,hu,⟨z,hz,(h z hz).mpr hzt⟩,hu'⟩

#check tower_exists
#check large_mono
#check large_succ
#print axioms tower_exists
#print axioms large_mono
#print axioms large_succ
end IU.SmallTests

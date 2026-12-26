import IU4102ActualAddressUniverse
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- An actual raw coordinate cylinder: at zero and limit one reads a
natural digit, and at successors one reads whether the edge bit is on. -/
def RawTest (D i k n m : V) : Prop :=
  ∃ F' d, val D i F' ∧ val F' k d ∧
    (((void i ∨ lim i) ∧ val d n m) ∨ ((∃ j, succ j i) ∧ n ∈ d))

def rawTestF (D i k n m : Nat) : F :=
  ex <| ex <| both (valF (D+2) (i+2) 1) <| both (valF 1 (k+2) 0) <|
    alt (both (alt (voidF (i+2)) (limF (i+2))) (valF 0 (n+2) (m+2)))
      (both (ex (succF 0 (i+3))) (.mem (n+2) 0))

theorem rawTestS (s : Nat → V) (D i k n m : Nat) :
    sat (rawTestF D i k n m) s ↔ RawTest (s D) (s i) (s k) (s n) (s m) := by
  simp only [rawTestF,RawTest,exS,andS,valS,orS,voidS,limS,succS,sat,push]

theorem rawTestDigit {w a D i F' k d n m : V} {V' : V → Prop}
    (ra : RawAddressData w a D) (fi : val D i F') (gf : graph F' (el w) V')
    (kd : val F' k d) (digit : void i ∨ lim i) :
    RawTest D i k n m ↔ val d n m := by
  constructor
  · rintro ⟨G,e,ig,ke,⟨_,h⟩|⟨⟨j,s⟩,_⟩⟩
    · have q := unique ra.family ig fi
      subst G
      exact (unique gf ke kd) ▸ h
    · rcases digit with zi|li
      · exact (zi j ((s j).mpr (.inr rfl))).elim
      · exact (li.2 ⟨j,s⟩).elim
  · exact fun h => ⟨F',d,fi,kd,.inl ⟨digit,h⟩⟩

theorem rawTestBit {w a D i j F' k d n m : V}
    (ra : RawAddressData w a D) (fi : val D i F')
    (kd : val F' k d) (sj : succ j i) :
    RawTest D i k n m ↔ n ∈ d := by
  constructor
  · rintro ⟨G,e,ig,ke,⟨h,_⟩|⟨_,h⟩⟩
    · rcases h with v|l
      · exact (v j ((sj j).mpr (.inr rfl))).elim
      · exact (l.2 ⟨j,sj⟩).elim
    · have q := unique ra.family ig fi
      subst G
      exact (unique (ra.successor i j F' fi sj) ke kd) ▸ h
  · exact fun h => ⟨F',d,fi,kd,.inr ⟨⟨j,sj⟩,h⟩⟩

theorem bitsInsideOmega (H : ZF V) {w x : V} (hw : omega w) (h : Bits x) : x ∈ w := by
  obtain ⟨z,zw,zz⟩ := hw.1.1
  rcases h with zx|⟨y,yz,s⟩
  · exact (emptyEq H zz zx) ▸ zw
  · have e := emptyEq H yz zz
    subst y
    obtain ⟨o,ow,so⟩ := hw.1.2 z zw
    exact (succEq H so s) ▸ ow

/-- The real printed coordinate cylinders distinguish all raw diagrams,
including noninjective rosters, all-zero masks and repeated paths. -/
theorem rawCoordinatesSeparate (H : ZF V) {w a D E : V} (hw : omega w)
    (d : RawAddressData w a D) (e : RawAddressData w a E)
    (tests : ∀ i k n m, i ∈ a → k ∈ w → n ∈ w → m ∈ w →
      (RawTest D i k n m ↔ RawTest E i k n m)) : D = E := by
  apply graphValUnique H d.family e.family
  intro i r
  have eq (i : V) (ia : i ∈ a) (f g : V) (fi : val D i f) (gi : val E i g) : f = g := by
    have matchGraph {f g : V} {U : V → Prop} (hf : graph f (el w) U) (hg : graph g (el w) U)
        (p : ∀ k x y, val f k x → val g k y → x = y) : f = g := by
      apply graphValUnique H hf hg
      intro k x
      refine ⟨?_,?_⟩
      · intro hx
        obtain ⟨y,hy⟩ := total hg (typed hf hx).1
        exact (p k x y hx hy).symm ▸ hy
      · intro hx
        obtain ⟨y,hy⟩ := total hf (typed hg hx).1
        exact (p k y x hy hx) ▸ hy
    have digitMatch {U : V → Prop} (hf : graph f (el w) U) (hg : graph g (el w) U)
        (idigit : void i ∨ lim i)
        (typedWord : ∀ x, U x → ∃ P : V → Prop, graph x (el w) P ∧ ∀ x', P x' → x' ∈ w)
        (wordDomain : ∀ x, U x → ∃ P : V → Prop, graph x (el w) P ∧ ∀ x', P x' → x' ∈ w) :
        f = g := by
      apply matchGraph hf hg
      intro k x y kx ky
      obtain ⟨P,px,hx⟩ := typedWord x (typed hf kx).2
      obtain ⟨Q,qy,hy⟩ := wordDomain y (typed hg ky).2
      apply graphValUnique H px qy
      intro n m
      have kw := (typed hf kx).1
      have one (nw : n ∈ w) (mw : m ∈ w) := (rawTestDigit d fi hf kx idigit).symm.trans
        ((tests i k n m ia kw nw mw).trans (rawTestDigit e gi hg ky idigit))
      exact ⟨fun v => (one (typed px v).1 (hx m (typed px v).2)).mp v,
        fun v => (one (typed qy v).1 (hy m (typed qy v).2)).mpr v⟩
    by_cases iz : void i
    · exact digitMatch (d.base i f fi iz) (e.base i g gi iz) (.inl iz)
        (fun _ h => ⟨Bits,h,fun _ h' => bitsInsideOmega H hw h'⟩)
        (fun _ h => ⟨Bits,h,fun _ h' => bitsInsideOmega H hw h'⟩)
    by_cases is : ∃ j, succ j i
    · obtain ⟨j,sj⟩ := is
      have hf := d.successor i j f fi sj
      have hg := e.successor i j g gi sj
      apply matchGraph hf hg
      intro k x y kx ky
      obtain ⟨z,zw,_⟩ := hw.1.1
      have kw := (typed hf kx).1
      apply ext H
      intro n
      have one (nw : n ∈ w) := (rawTestBit d fi kx sj (m := z)).symm.trans
        ((tests i k n z ia kw nw zw).trans (rawTestBit e gi ky sj))
      exact ⟨fun v => (one ((typed hf kx).2 n v)).mp v,
        fun v => (one ((typed hg ky).2 n v)).mpr v⟩
    · have il : lim i := ⟨iz,is⟩
      exact digitMatch (d.limit i f fi il) (e.limit i g gi il) (.inr il)
        (fun _ h => ⟨el w,h,fun _ h' => h'⟩) (fun _ h => ⟨el w,h,fun _ h' => h'⟩)
  constructor
  · intro v
    have ia := (typed d.family v).1
    obtain ⟨g,g'⟩ := total e.family ia
    exact (eq i ia r g v g').symm ▸ g'
  · intro v
    have ia := (typed e.family v).1
    obtain ⟨f,f'⟩ := total d.family ia
    exact (eq i ia f r f' v) ▸ f'

end IU4102.Native

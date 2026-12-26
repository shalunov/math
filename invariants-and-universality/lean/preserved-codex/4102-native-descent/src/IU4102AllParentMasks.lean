import IU4102FixedAnchorBranch
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def LastDigitMask (W S n k U : V) : Prop :=
  ∃ t d, val W t k ∧ val t n d ∧ val S d U

def lastDigitMaskF (W S n k U : Nat) : F :=
  ex <| ex <| both (valF (W+2) 1 (k+2)) (both (valF 1 (n+2) 0) (valF (S+2) 0 (U+2)))

theorem lastDigitMaskS (s : Nat → V) (W S n k U : Nat) :
    sat (lastDigitMaskF W S n k U) s ↔ LastDigitMask (s W) (s S) (s n) (s k) (s U) := by
  simp only [lastDigitMaskF,LastDigitMask,andS,exS,valS,push]

def ChildMaskGraph (w W S n D : V) : Prop :=
  graph D (el w) (fun U => sub U w) ∧ ∀ k U, val D k U ↔ k ∈ w ∧ LastDigitMask W S n k U

def maskGraphF (w f : Nat) : F :=
  both (.all (.imp (.mem 0 (f+1)) (ex (ex
    (both (.mem 1 (w+3)) (both (subF 0 (w+3)) (pairF 2 1 0)))))))
    (.all (.imp (.mem 0 (w+1)) (totalF (f+1) 0)))

theorem maskGraphS (s : Nat → V) (w f : Nat) :
    sat (maskGraphF w f) s ↔ graph (s f) (el (s w)) (fun U => sub U (s w)) := by
  simp only [maskGraphF,graph,el,sat,andS,exS,subS,pairS,totalS,push]

def childMaskGraphF (w W S n D : Nat) : F :=
  both (maskGraphF w D)
    (.all (.all (iffF (valF (D+2) 1 0)
      (both (.mem 1 (w+2)) (lastDigitMaskF (W+2) (S+2) (n+2) 1 0)))))

theorem childMaskGraphS (s : Nat → V) (w W S n D : Nat) :
    sat (childMaskGraphF w W S n D) s ↔ ChildMaskGraph (s w) (s W) (s S) (s n) (s D) := by
  simp only [childMaskGraphF,ChildMaskGraph,andS,maskGraphS,sat,iffS,valS,lastDigitMaskS,push]

/-- Actual mask payload distributed on the exact word-to-slot
bijection. Every previously fixed parent receives the whole bank,
because the last physical digit is read independently of the prefix.
This preserves the parent's actual separate marker field. -/
theorem actualChildMaskGraph (H : ZF V) {w W S n b : V} (sn : succ n b)
    (ge : graph W (fun word => maps word b w) (el w)) (ontoE : onto W (el w))
    (injE : inj W) (gS : graph S (el w) (fun M => sub M w)) :
    ∃ D, ChildMaskGraph w W S n D := by
  exact makeGraph H ⟨w,fun _ => Iff.rfl⟩ (LastDigitMask W S n)
    (ex (both (pairF 1 2 0) (lastDigitMaskF 3 4 5 2 0)))
    (push W (push S fun _ => n)) (by intros; simp only [exS,andS,pairS,lastDigitMaskS,push])
    (fun _ _ _ ⟨_,_,_,_,dU⟩ => (typed gS dU).2) (by
      intro k kw
      obtain ⟨t,tk⟩ := ontoE k kw
      have gt := (typed ge tk).1
      obtain ⟨d,nd⟩ := total gt (succMem sn)
      obtain ⟨U,dU⟩ := total gS (typed gt nd).2
      refine ⟨U,fun M => ⟨?_,fun e => ⟨t,d,tk,nd,e.symm ▸ dU⟩⟩⟩
      rintro ⟨t',d',tk',nd',d'M⟩
      have te := injE t' t k tk' tk
      subst t'
      have de := unique gt nd' nd
      subst d'
      exact unique gS d'M dU)

theorem childMaskEveryPhysicalParent (H : ZF V) {w W S n b D h d U : V} (sn : succ n b)
    (ge : graph W (fun word => maps word b w) (el w)) (gD : ChildMaskGraph w W S n D)
    (hd : maps h n w) (dw : d ∈ w) (dU : val S d U) :
    ∃ t k, appendAt h n d t ∧ val W t k ∧ val D k U := by
  obtain ⟨t,at'⟩ := appendExists H h n d
  obtain ⟨k,tk⟩ := total ge (appendMaps H hd sn dw at')
  exact ⟨t,k,at',tk,(gD.2 k U).mpr ⟨(typed ge tk).2,t,d,tk,(appendRead H at').mpr (.inr ⟨rfl,rfl⟩),dU⟩⟩

theorem childMaskAtPhysicalWord {w W S n b D t k d U : V}
    (ge : graph W (fun word => maps word b w) (el w)) (tk : val W t k)
    (gD : ChildMaskGraph w W S n D) (nd : val t n d) (dU : val S d U) :
    val D k U :=
  (gD.2 k U).mpr ⟨(typed ge tk).2,t,d,tk,nd,dU⟩

/-- The successor row really seen at the addressed child is the
actual decoded output with the prescribed mask and the actual,
unmodified parent marker. No assumption of parent-invariance of
the *entire* predecessor code is made. -/
theorem actualChildSelectedRow (H : ZF V)
    {w C M P R i j D prev G K d W S n b h digit U F' : V}
    (sn : succ n b) (ge : graph W (fun word => maps word b w) (el w))
    (mask : ChildMaskGraph w W S n D) (hpref : maps h n w) (dw : digit ∈ w) (dU : val S digit U)
    (actual : AddressedRoster w C i j M P R D prev G K d F') :
    ∃ t k f mark, appendAt h n digit t ∧ val W t k ∧ val F' k f ∧
      SlotMarker M P R G K d k j mark ∧ PaddedOutput w C j U prev G mark f := by
  obtain ⟨t,k,ap,tk,kU⟩ := childMaskEveryPhysicalParent H sn ge mask hpref dw dU
  have kw := (typed ge tk).2
  obtain ⟨f,kf⟩ := total actual.1 kw
  obtain ⟨V',mark,kV,hm,pad⟩ := ((actual.2 k f).mp kf).2
  have e := unique mask.1 kV kU
  exact ⟨t,k,f,mark,ap,tk,kf,hm,e ▸ pad⟩

end IU4102.Native

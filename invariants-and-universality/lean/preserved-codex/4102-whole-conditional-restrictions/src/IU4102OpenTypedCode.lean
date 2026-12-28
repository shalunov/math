import IU4102MatchOpen
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def rawCoordinateF (w X p : Nat) : F :=
  both (.all (.imp (.mem 0 (p+1)) (ex (ex
    (both (mapsF 1 (w+3) (w+3)) (both (.mem 0 (X+3)) (pairF 2 1 0))))))) <|
    .all <| .imp (mapsF 0 (w+1) (w+1)) <| ex <| .all <| iffF (valF (p+3) 2 0) (.eq 0 1)

theorem rawCoordinateS (s : Nat → V) (w X p : Nat) :
    sat (rawCoordinateF w X p) s ↔ graph (s p) (RealStream (s w)) (el (s X)) := by
  simp only [rawCoordinateF,graph,RealStream,el,andS,sat,exS,mapsS,pairS,iffS,valS,push]

def rawChartF (w X p q : Nat) : F :=
  both (rawCoordinateF w X p) (rawCoordinateF w X q)

theorem rawChartS (s : Nat → V) (w X p q : Nat) :
    sat (rawChartF w X p q) s ↔ RawChart (s w) (s X) (s p) (s q) := by
  simp only [rawChartF,RawChart,andS,rawCoordinateS]

def readsContinuouslyF (w I z o N p q : Nat) : F :=
  .all <| .all <| .all <| .imp (valF (p+3) 2 1) <| .imp (valF (q+3) 2 0) <|
    .all <| .imp (.mem 0 (w+4)) <| ex <| both (.mem 0 (w+5)) <|
    .all <| .all <| .all <| .imp (valF (p+8) 2 1) <| .imp (valF (q+8) 2 0) <|
    .imp (internalSameWordF 2 7 3) <| both (nearF (w+8) (I+8) (z+8) (o+8) (N+8) 4 1 6)
      (nearF (w+8) (I+8) (z+8) (o+8) (N+8) 4 0 5)

theorem readsContinuouslyS (s : Nat → V) (w I z o N p q : Nat) :
    sat (readsContinuouslyF w I z o N p q) s ↔
      ReadsContinuously (s w) (s I) (s z) (s o) (s N) (s p) (s q) := by
  simp only [readsContinuouslyF,ReadsContinuously,sat,valS,exS,andS,internalSameWordS,nearS,push]

def fullTypedChartF (w _a I z o N X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁ : Nat) : F :=
  both (rawChartF w X V₀ V₁) <| both (readsContinuouslyF w I z o N V₀ V₁) <|
    .all <| .all <| iffF (ex (both (valF (V₀+3) 0 2) (valF (V₁+3) 0 1))) <|
    both (.mem 1 (X+2)) <| both (.mem 0 (X+2)) <|
    typedPairF (k+2) (i+2) (j+2) (c₀+2) (c₁+2) (p₀+2) (p₁+2) (q₀+2) (q₁+2) (e₀+2) (e₁+2) 1 0

theorem fullTypedChartS (s : Nat → V) (w a I z o N X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁ : Nat) :
    sat (fullTypedChartF w a I z o N X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁) s ↔
      FullTypedChart (s w) (s a) (s I) (s z) (s o) (s N) (s X) (s k) (s i) (s j)
        (s c₀) (s c₁) (s p₀) (s p₁) (s q₀) (s q₁) (s e₀) (s e₁) (s V₀) (s V₁) := by
  simp only [fullTypedChartF,andS,rawChartS,readsContinuouslyS,sat,iffS,exS,valS,typedPairS,push]
  exact ⟨fun ⟨g,c,r⟩ => ⟨g,c,r⟩,fun h => ⟨h.graphs,h.continuous,h.exactRange⟩⟩

def keepTypedF (w I z o N V₀ V₁ : Nat) : F :=
  .all <| .all <| .all <| .all <| .all <| .all <| .all <|
    .imp (valF (V₀+7) 6 5) <| .imp (valF (V₁+7) 6 4) <|
    .imp (valF (V₀+7) 3 2) <| .imp (valF (V₁+7) 3 1) <|
    .imp (.mem 0 (w+7)) <| .imp (internalSameWordF 6 3 0) <|
    both (nearF (w+7) (I+7) (z+7) (o+7) (N+7) 0 5 2)
      (nearF (w+7) (I+7) (z+7) (o+7) (N+7) 0 4 1)

def reopenTypedF (w I z o N X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁ : Nat) : F :=
  .all <| .all <| .all <| .all <| .all <| .all <|
    .imp (valF (V₀+6) 5 4) <| .imp (valF (V₁+6) 5 3) <|
    .imp (.mem 2 (X+6)) <| .imp (.mem 1 (X+6)) <|
    .imp (typedPairF (k+6) (i+6) (j+6) (c₀+6) (c₁+6) (p₀+6) (p₁+6) (q₀+6) (q₁+6)
      (e₀+6) (e₁+6) 2 1) <| .imp (.mem 0 (w+6)) <|
    .imp (nearF (w+6) (I+6) (z+6) (o+6) (N+6) 0 4 2) <|
    .imp (nearF (w+6) (I+6) (z+6) (o+6) (N+6) 0 3 1) <|
    ex <| both (mapsF 0 (w+7) (w+7)) <| both (internalSameWordF 6 0 1) <|
      both (valF (V₀+7) 0 3) (valF (V₁+7) 0 2)

def openTypedChartF (w a I z o N X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁ : Nat) : F :=
  both (fullTypedChartF w a I z o N X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁) <|
    both (keepTypedF w I z o N V₀ V₁) (reopenTypedF w I z o N X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁)

theorem openTypedChartS (s : Nat → V) (w a I z o N X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁ : Nat) :
    sat (openTypedChartF w a I z o N X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁) s ↔
      OpenTypedChart (s w) (s a) (s I) (s z) (s o) (s N) (s X) (s k) (s i) (s j)
        (s c₀) (s c₁) (s p₀) (s p₁) (s q₀) (s q₁) (s e₀) (s e₁) (s V₀) (s V₁) := by
  simp only [openTypedChartF,andS,fullTypedChartS,keepTypedF,reopenTypedF,sat,valS,
    internalSameWordS,nearS,typedPairS,exS,mapsS,push]
  exact ⟨fun ⟨g,k,r⟩ => ⟨g,k,r⟩,fun h => ⟨h.toFullTypedChart,h.keep,h.reopen⟩⟩

#print axioms rawChartS
#print axioms readsContinuouslyS
#print axioms fullTypedChartS
#print axioms openTypedChartS
end IU4102.Native

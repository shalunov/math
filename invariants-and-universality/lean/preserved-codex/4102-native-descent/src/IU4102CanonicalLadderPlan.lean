import IU4102CanonicalRungRoute
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def LadderDomainSet (L i D : V) : Prop := ∀ k, k ∈ D ↔ LadderDomain L i k

def ladderDomainSetF (L i D : Nat) : F :=
  .all (iffF (.mem 0 (D+1)) (ladderDomainF (L+1) (i+1) 0))

theorem ladderDomainSetS (s : Nat → V) (L i D : Nat) :
    sat (ladderDomainSetF L i D) s ↔ LadderDomainSet (s L) (s i) (s D) := by
  simp only [ladderDomainSetF,LadderDomainSet,sat,iffS,ladderDomainS,push]

theorem ladderDomainProperties (H : ZF V) {w a L i D z : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (ia : le i a) (li : lim i)
    (zw : z ∈ w) (zz : void z) (dom : LadderDomainSet L i D) :
    ord D ∧ z ∈ i ∧ z ∈ D ∧ sub D i ∧ ∀ d, d ∈ D → ∃ k, k ∈ D ∧ d ∈ k := by
  have oi := leOrd ha ia
  have zi := emptyBelow H zz oi li.1
  have wi : sub w i := hw.2 i ⟨⟨z,zi,zz⟩,fun d di => by
    obtain ⟨k,dk⟩ := adjunction H d d
    exact ⟨k,succStaysInLimit H oi li di dk,dk⟩⟩
  obtain ⟨f,if'⟩ := total lad.1 (x := i) ⟨ia,li⟩
  have equal {T : V} (g : maps f T i) : D = T := by
    refine ext H fun n => (dom n).trans ⟨?_,?_⟩
    · rintro ⟨r,g',ig,nr⟩
      exact (typed g ((unique lad.1 ig if') ▸ nr)).1
    · intro nd
      obtain ⟨r,nr⟩ := total g nd
      exact ⟨r,f,if',nr⟩
  rcases lad.2 i f if' with id'|cof
  · have e := equal id'.1
    subst D
    exact ⟨oi,zi,zi,fun _ h => h,fun d di => by
      obtain ⟨k,dk⟩ := adjunction H d d
      exact ⟨k,succStaysInLimit H oi li di dk,succMem dk⟩⟩
  · have e := equal cof.1
    subst D
    exact ⟨omegaOrd H hw,zi,zw,wi,fun d di => by
      obtain ⟨k,kw,dk⟩ := hw.1.2 d di
      exact ⟨k,kw,succMem dk⟩⟩

def RestrictedRankNames (w D I S : V) : Prop :=
  maps S D w ∧ ∀ k n, val S k n ↔ k ∈ D ∧ val I k n

def restrictedRankNamesF (w D I S : Nat) : F :=
  both (mapsF S D w) <| .all <| .all <| iffF (valF (S+2) 1 0)
    (both (.mem 1 (D+2)) (valF (I+2) 1 0))

theorem restrictedRankNamesS (s : Nat → V) (w D I S : Nat) :
    sat (restrictedRankNamesF w D I S) s ↔ RestrictedRankNames (s w) (s D) (s I) (s S) := by
  simp only [restrictedRankNamesF,RestrictedRankNames,andS,mapsS,sat,iffS,valS,push]

def RankRequestMap (w L i S z M : V) : Prop :=
  maps M w i ∧ ∀ n t, val M n t ↔ n ∈ w ∧ RankRequest L i S z n t

def rankRequestMapF (w L i S z M : Nat) : F :=
  both (mapsF M w i) <| .all <| .all <| iffF (valF (M+2) 1 0)
    (both (.mem 1 (w+2)) (rankRequestF (L+2) (i+2) (S+2) (z+2) 1 0))

theorem rankRequestMapS (s : Nat → V) (w L i S z M : Nat) :
    sat (rankRequestMapF w L i S z M) s ↔ RankRequestMap
      (s w) (s L) (s i) (s S) (s z) (s M) := by
  simp only [rankRequestMapF,RankRequestMap,andS,mapsS,sat,iffS,valS,rankRequestS,push]

theorem actualRankRequestMap (H : ZF V) {w a i L D S z : V} (lad : ladder w a L)
    (zi : z ∈ i) (dom : LadderDomainSet L i D) (gS : maps S D w) (is : inj S) :
    ∃ M, RankRequestMap w L i S z M := by
  refine makeGraph H ⟨w,fun _ => Iff.rfl⟩ (RankRequest L i S z)
    (ex (both (pairF 1 2 0) (rankRequestF 3 4 5 6 2 0)))
    (push L (push i (push S fun _ => z))) (by intros; simp only [exS,andS,pairS,rankRequestS,push]) ?_ ?_
  · rintro _ r _ (⟨_,_,kr⟩|⟨_,e⟩)
    · exact ladderRankBelow lad kr
    · exact e.symm ▸ zi
  · intro n nw
    by_cases active : ∃ k, val S k n
    · obtain ⟨k,kn⟩ := active
      obtain ⟨r,kr⟩ := (dom k).mp (typed gS kn).1
      refine ⟨r,fun r' => ⟨?_,fun e => .inl ⟨k,kn,e.symm ▸ kr⟩⟩⟩
      rintro (⟨k',kn',kr'⟩|⟨no,_⟩)
      · have e := is k' k n kn' kn
        subst k'
        exact ladderRankUnique lad kr' kr
      · exact (no ⟨k,kn⟩).elim
    · refine ⟨z,fun r => ⟨?_,fun e => .inr ⟨active,e⟩⟩⟩
      rintro (⟨k,kn,_⟩|⟨_,e⟩)
      · exact (active ⟨k,kn⟩).elim
      · exact e

/-- Pure membership witness for the canonical coordinate plan.
Neither source nor target code values occur in this statement. -/
def CanonicalLadderPlan (w L L' i I z G : V) : Prop :=
  ∃ D D' S M K, LadderDomainSet L i D ∧ LadderDomainSet L' i D' ∧
    RestrictedRankNames w D I S ∧ RankRequestMap w L i S z M ∧
    CanonicalRungRoute w L' i M D' z K ∧ maps G D D' ∧ WordTranslation K S G

def canonicalLadderPlanF (w L L' i I z G : Nat) : F :=
  ex <| ex <| ex <| ex <| ex <| both (ladderDomainSetF (L+5) (i+5) 4) <|
    both (ladderDomainSetF (L'+5) (i+5) 3) <| both (restrictedRankNamesF (w+5) 4 (I+5) 2) <|
      both (rankRequestMapF (w+5) (L+5) (i+5) 2 (z+5) 1) <|
      both (canonicalRungRouteF (w+5) (L'+5) (i+5) 1 3 (z+5) 0) <|
        both (mapsF (G+5) 4 3) (wordTranslationF 0 2 (G+5))

theorem canonicalLadderPlanS (s : Nat → V) (w L L' i I z G : Nat) :
    sat (canonicalLadderPlanF w L L' i I z G) s ↔ CanonicalLadderPlan
      (s w) (s L) (s L') (s i) (s I) (s z) (s G) := by
  simp only [canonicalLadderPlanF,CanonicalLadderPlan,exS,andS,ladderDomainSetS,restrictedRankNamesS,
    rankRequestMapS,canonicalRungRouteS,mapsS,wordTranslationS,push]

theorem canonicalPlanUnique (H : ZF V) {w L L' i I z G G' : V} (hw : omega w)
    (oD : ∀ D, LadderDomainSet L' i D → ord D)
    (old : CanonicalLadderPlan w L L' i I z G) (new : CanonicalLadderPlan w L L' i I z G') :
    G = G' := by
  obtain ⟨D,D',S,M,K,ds,dt,gS,gM,gK,gG,eG⟩ := old
  obtain ⟨E,E',S',M',K',es,et,gS',gM',gK',gG',eG'⟩ := new
  have ed := ext H fun k => (es k).trans (ds k).symm
  have ed' := ext H fun k => (et k).trans (dt k).symm
  subst E; subst E'
  have e := graphValUnique H gS'.1 gS.1 fun k n => (gS'.2 k n).trans (gS.2 k n).symm
  subst S'
  have e := graphValUnique H gM'.1 gM.1 fun k n => (gM'.2 k n).trans (gM.2 k n).symm
  subst M'
  have e := canonicalRungRouteUnique H hw (oD D' dt) gK' gK
  subst K'
  exact graphValUnique H gG gG' fun k n => (eG k n).trans (eG' k n).symm

end IU4102.Native

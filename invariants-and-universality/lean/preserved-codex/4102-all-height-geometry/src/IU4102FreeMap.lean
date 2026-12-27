import IU4102FreeDiagram
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def NamedLetters (w d S U z J₀ t X I : V) : Prop :=
  ∃ p D, pair p d t ∧ DescendantRun w S U z p D ∧ (∀ q, q ∈ X ↔ IsDescendant D q) ∧
    maps I X w ∧ ∀ q n, val I q n ↔ q ∈ X ∧ FirstWordName w S U z p J₀ q n

def namedLettersF (w d S U z J₀ t X I : Nat) : F :=
  ex <| ex <| both (pairF 1 (d+2) (t+2)) <|
    both (descendantRunF (w+2) (S+2) (U+2) (z+2) 1 0) <|
    both (.all (iffF (.mem 0 (X+3)) (isDescendantF 1 0))) <|
    both (mapsF (I+2) (X+2) (w+2)) <| .all <| .all <| iffF (valF (I+4) 1 0)
      (both (.mem 1 (X+4)) (firstWordNameF (w+4) (S+4) (U+4) (z+4) 3 (J₀+4) 1 0))

theorem namedLettersS (s : Nat → V) (w d S U z J₀ t X I : Nat) :
    sat (namedLettersF w d S U z J₀ t X I) s ↔
      NamedLetters (s w) (s d) (s S) (s U) (s z) (s J₀) (s t) (s X) (s I) := by
  simp only [namedLettersF,NamedLetters,exS,andS,pairS,descendantRunS,sat,iffS,isDescendantS,mapsS,valS,firstWordNameS,push]

theorem NamedLetters.functional (H : ZF V) {w d S U z J₀ t X I Y J : V} (hw : omega w) (zz : void z)
    (p : NamedLetters w d S U z J₀ t X I) (q : NamedLetters w d S U z J₀ t Y J) :
    X = Y ∧ I = J := by
  obtain ⟨r,D,rt,run,ed,gi,ei⟩ := p
  obtain ⟨s,D',st,run',ed',gj,ej⟩ := q
  have er := pairEq H st rt
  subst s
  have e := descendantRunUnique H hw zz run' run
  subst D'
  have ey := ext H (fun v => (ed' v).trans (ed v).symm)
  subst Y
  exact ⟨rfl,graphValUnique H gi gj fun v n => (ei v n).trans (ej v n).symm⟩

theorem actualNamedLetters (H : ZF V) {w d S C E Q U z J₀ : V}
    (hw : omega w) (od : ord d) (lad : ladder w d S) (tw : tower w d S C E Q)
    (slots : ∀ i, le i d → lim i → ∀ n, LadderDomain S i n ↔ n ∈ w)
    (zw : z ∈ w) (zz : void z) (dom : ∀ p, p ∈ U ↔ RankedCode C d p)
    (gj : graph J₀ (history w) (el w)) (ij : inj J₀) :
    ∀ t, row C d t → ∃ X I, NamedLetters w d S U z J₀ t X I ∧ Letters w d S C X I := by
  obtain ⟨A,gA,tA⟩ := occupiedBank H hw od lad tw
  obtain ⟨N,gn,en⟩ := actualCanonicalUnfoldedBank H hw lad tw slots zw zz dom gA tA gj ij
  intro t ct
  obtain ⟨b,tb⟩ := total gn ct
  have can := ((en t b).mp tb).2
  obtain ⟨D,X,I,T,p,pr,rec⟩ := canonicalRecords H hw od lad tw slots zz dom gj ij ct can
  obtain ⟨q,D',Y,J,T',qt,pr',run,et,gI,eI,_⟩ := can
  have ep := pairEq H qt rec.root
  subst q
  have ed := descendantRunUnique H hw zz run rec.layer
  subst D'
  have ey := ext H fun v => (et v).trans (rec.descendants v).symm
  have ej := (pairInj pr' pr).1
  subst Y; subst J
  exact ⟨X,I,⟨p,D,rec.root,run,et,gI,eI⟩,rec.letters H hw od lad tw⟩

def FreeImage (w a L W u f S E' d z g e D₀ U J₀ t D : V) : Prop :=
  ∃ X I, NamedLetters w d S U z J₀ t X I ∧ FreeDiagram w a L W u f S E' d z g e t X I D₀ D

def freeImageF (w a L W u f S E' d z g e D₀ U J₀ t D : Nat) : F :=
  ex <| ex <| both (namedLettersF (w+2) (d+2) (S+2) (U+2) (z+2) (J₀+2) (t+2) 1 0)
    (freeDiagramF (w+2) (a+2) (L+2) (W+2) (u+2) (f+2) (S+2) (E'+2) (d+2) (z+2) (g+2) (e+2)
      (t+2) 1 0 (D₀+2) (D+2))

theorem freeImageS (s : Nat → V) (w a L W u f S E' d z g e D₀ U J₀ t D : Nat) :
    sat (freeImageF w a L W u f S E' d z g e D₀ U J₀ t D) s ↔
      FreeImage (s w) (s a) (s L) (s W) (s u) (s f) (s S) (s E') (s d) (s z) (s g) (s e) (s D₀) (s U) (s J₀) (s t) (s D) := by
  simp only [freeImageF,FreeImage,exS,andS,namedLettersS,freeDiagramS,push]

theorem FixedBank.makeFreeMap (H : ZF V)
    {w a L W C E P A G K M X₀ B u v d f S C' E' Q' z g e D₀ U J₀ : V}
    (h : FixedBank w a L C E W P A G K M X₀ B)
    (hw : omega w) (ha : ord a) (lad : ladder w a L)
    (free : FreeLadder w a L u v d f S) (tw' : tower w d S C' E' Q')
    (zw : z ∈ w) (zz : void z) (tag : ReservedTag C' E' z g e)
    (base : D₀ ∈ X₀) (dom : ∀ p, p ∈ U ↔ RankedCode C' d p)
    (gj : graph J₀ (history w) (el w)) (ij : inj J₀) :
    ∃ F₀, graph F₀ (row C' d) (el X₀) ∧
      ∀ t D, val F₀ t D → ∃ X I, NamedLetters w d S U z J₀ t X I ∧ Letters w d S C' X I ∧
        FreeDiagram w a L W u f S E' d z g e t X I D₀ D := by
  have obtainNames := actualNamedLetters H hw (leOrd ha free.bounds.2.2) free.ladder' tw'
    free.slots zw zz dom gj ij
  obtain ⟨F₀,g₀,e₀⟩ := codedGraph (T := el X₀) H (rowSet tw'.1 (.inr rfl))
    (FreeImage w a L W u f S E' d z g e D₀ U J₀) (freeImageF 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 1 0)
    (push w (push a (push L (push W (push u (push f (push S (push E' (push d (push z (push g (push e (push D₀ (push U (fun _ => J₀)))))))))))))))
    (by intros; simp only [freeImageS,push]) (by
      intro t ct
      obtain ⟨X,I,names,sym⟩ := obtainNames t ct
      obtain ⟨D,dx,ed⟩ := h.makeFreeDiagram H hw ha lad free tw' zw zz tag sym base t
      refine ⟨D,dx,fun D' => ⟨?_,fun eq => ⟨X,I,names,(ed D').mpr eq⟩⟩⟩
      rintro ⟨Y,J,names',dd⟩
      obtain ⟨ey,ej⟩ := names'.functional H hw zz names
      subst Y; subst J
      exact (ed D').mp dd)
  refine ⟨F₀,g₀,?_⟩
  intro t D td
  obtain ⟨ct,Y,J,names',dd⟩ := (e₀ t D).mp td
  obtain ⟨X,I,names,sym⟩ := obtainNames t ct
  obtain ⟨ey,ej⟩ := names'.functional H hw zz names
  subst Y; subst J
  exact ⟨X,I,names,sym,dd⟩

end IU4102.Native

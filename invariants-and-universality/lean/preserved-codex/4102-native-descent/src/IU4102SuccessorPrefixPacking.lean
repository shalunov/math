import IU4102ActualLimitUpperUniverse
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def SuccessorPrefixCode (w C b B V' g h d D z : V) : Prop :=
  ∃ J f p m, val B D J ∧ val J b f ∧ val V' D p ∧
    ParentMarker g h d (some p) m ∧ PaddedOutput w C b w f g m z

def successorPrefixCodeF (w C b B V' g h D z : Nat) : F :=
  ex <| ex <| ex <| ex <| both (valF (B+4) (D+4) 3) <| both (valF 3 (b+4) 2) <|
    both (valF (V'+4) (D+4) 1) <| both (markerChildF (g+4) (h+4) 1 0)
      (paddedOutputF (w+4) (C+4) (b+4) (w+4) 2 (g+4) 0 (z+4))

theorem successorPrefixCodeS (s : Nat → V) (w C b B V' g h d D z : Nat) :
    sat (successorPrefixCodeF w C b B V' g h D z) s ↔ SuccessorPrefixCode
      (s w) (s C) (s b) (s B) (s V') (s g) (s h) (s d) (s D) (s z) := by
  simp only [successorPrefixCodeF,SuccessorPrefixCode,exS,andS,valS,markerChildS (d := d+4),
    paddedOutputS,push]

theorem fullSelectedMatch {w C E b f g : V} (hf : RankedRoster w C b f) (hg : RankedRoster w C b g) :
    SelectedMatch E b w w f g ↔ hit E b f g := by
  exact ⟨fun h k x kx => by
      obtain ⟨l,y,_,ly,xy⟩ := h k x (typed hf kx).1 kx
      exact ⟨l,y,ly,xy⟩,
    fun h k x _ kx => by
      obtain ⟨l,y,ly,xy⟩ := h k x kx
      exact ⟨l,y,(typed hg ly).1,ly,xy⟩⟩

/-- Add the whole current raw roster to an exact predecessor-prefix
code by one binary tag for its member codes and a disjoint marker for
the predecessor-prefix code itself. This is a single actual internal
map, not a separate witness for each pair of diagrams. -/
theorem actualSuccessorPrefixStep (H : ZF V)
    {w a L C E Q X B V' g h d b i : V} (hw : omega w) (ha : ord a)
    (lad : ladder w a L) (tw : tower w a L C E Q) (ia : le i a) (s : succ b i)
    (hB : fam B (el X))
    (bank : ∀ D J, val B D J → fam J (el a) ∧ ∀ r f, val J r f → RankedRoster w C r f)
    (vp : graph V' (el X) (row C b))
    (prev : ∀ D U x y, val V' D x → val V' U y →
      (rel E b x y ↔ ∀ r, r ∈ b → EvaluatedMatch B E r D U))
    (tag : BinaryRankTags C E b g h) (cd : row C b d) :
    ∃ Y, graph Y (el X) (row C i) ∧
      (∀ D z, val Y D z ↔ D ∈ X ∧ SuccessorPrefixCode w C b B V' g h d D z) ∧
      ∀ D U x y, val Y D x → val Y U y →
        (rel E i x y ↔ ∀ r, r ∈ i → EvaluatedMatch B E r D U) := by
  have bi := (s b).mpr (.inr rfl)
  have ba := subOfLe ha ia b bi
  obtain ⟨Y,gY,eY⟩ := makeGraph (A := el X) (B := row C i) H ⟨X,fun _ => Iff.rfl⟩
    (SuccessorPrefixCode w C b B V' g h d)
    (ex (both (pairF 1 2 0) (successorPrefixCodeF 3 4 5 6 7 8 9 2 0)))
    (push w (push C (push b (push B (push V' (push g (push h (fun _ => d))))))))
    (by intros; simp only [exS,andS,pairS,successorPrefixCodeS (d := 10),push])
    (by
      rintro D z _ ⟨_,_,_,_,_,_,_,_,hf,_⟩
      exact (successorDiagramRow H tw ia s z).mpr hf)
    (by
      intro D DX
      obtain ⟨J,dj⟩ := total hB DX
      have jj := (bank D J dj).1
      obtain ⟨f,bf⟩ := total jj ba
      have gf := (bank D J dj).2 b f bf
      obtain ⟨p,dp⟩ := total vp DX
      obtain ⟨m,mm,cm⟩ := parentMarkerExists tag cd
        (show ParentIn C b (some p) from (typed vp dp).2)
      obtain ⟨z,hz,ez⟩ := paddedGraph (S := w) H hw gf tag.first cm
      refine ⟨z,fun z' => ⟨?_,fun e => ⟨J,f,p,m,dj,bf,dp,mm,e.symm ▸ ⟨hz,ez⟩⟩⟩⟩
      rintro ⟨J',f',p',m',dj',bf',dp',mm',hz',ez'⟩
      have e := unique hB dj' dj
      subst J'
      have e := unique jj bf' bf
      have e' := unique vp dp' dp
      subst f'; subst p'
      have e := markerUnique tag mm' mm
      subst m'
      exact graphValUnique H hz' hz fun k y => (ez' k y).trans (ez k y).symm)
  refine ⟨Y,gY,eY,?_⟩
  intro D U x y dx uy
  obtain ⟨_,J,f,p,m,dj,bf,dp,mm,fx,ex⟩ := (eY D x).mp dx
  obtain ⟨_,S,F'',q,n,us,bF,uq,nn,fy,ey⟩ := (eY U y).mp uy
  have gf := (bank D J dj).2 b f bf
  have gg := (bank U S us).2 b F'' bF
  have eq := towerEquiv H tw lad ha (.inl ba)
  have fw := paddedMarkerHit hw (fun _ h => h) (fun _ h => h) tag.first gf gg eq.2.1 tag.firstEq
    (fun _ _ h => markerApart tag h mm) (fun _ _ h => markerApart tag h nn) ex ey
  have bw := paddedMarkerHit hw (fun _ h => h) (fun _ h => h) tag.first gg gf eq.2.1 tag.firstEq
    (fun _ _ h => markerApart tag h nn) (fun _ _ h => markerApart tag h mm) ey ex
  have ps := parentMarkerEq tag eq.1 eq.2.1 mm nn
  have present : EvaluatedMatch B E b D U ↔ SelectedMatch E b w w f F'' ∧ SelectedMatch E b w w F'' f := by
    refine ⟨?_,?_⟩
    · rintro ⟨J',S',f',g',dj',us',bf',bg',fw',bw'⟩
      have e := unique hB dj' dj
      have e' := unique hB us' us
      subst J'; subst S'
      have e := unique (bank D J dj).1 bf' bf
      have e' := unique (bank U S us).1 bg' bF
      subst f'; subst g'
      exact ⟨(fullSelectedMatch gf gg).mpr fw',(fullSelectedMatch gg gf).mpr bw'⟩
    · rintro ⟨a,d⟩
      exact ⟨J,S,f,F'',dj,us,bf,bF,(fullSelectedMatch gf gg).mp a,(fullSelectedMatch gg gf).mp d⟩
  constructor
  · intro e r ri
    rcases ((relSame H tw ia).mp e).2.2 with e'|⟨k,sk,h1,h2⟩|e'
    · exact (e'.1 b bi).elim
    · have kk := succUniq H sk s
      subst k
      rcases (s r).mp ri with rb|rb
      · exact ((prev D U p q dp uq).mp (ps.mp (fw.mp h1).2)) r rb
      · subst r
        exact present.mpr ⟨(fw.mp h1).1,(bw.mp h2).1⟩
    · exact (e'.1.2 ⟨b,s⟩).elim
  · intro all
    have h' := ps.mpr ((prev D U p q dp uq).mpr
      (fun r rb => all r ((s r).mpr (.inl rb))))
    have edges := present.mp (all b bi)
    exact (relSame H tw ia).mpr ⟨(successorDiagramRow H tw ia s x).mpr fx,
      (successorDiagramRow H tw ia s y).mpr fy,.inr (.inl
        ⟨b,s,fw.mpr ⟨edges.1,h'⟩,bw.mpr ⟨edges.2,eq.2.1 m n h'⟩⟩)⟩

end IU4102.Native

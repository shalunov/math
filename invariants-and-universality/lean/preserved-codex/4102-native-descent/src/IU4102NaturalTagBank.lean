import IU4102NaturalRankTags
import IU4102FixedLimitInjective
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem naturalTagRunUnique (H : ZF V) {w C r G K z x S T : V} (hw : omega w) (zz : void z)
    (gs : graph K (row C r) (row C r)) (gt : graph G (row C r) (row C r))
    (s : NaturalTagRun w C r G K z x S) (t : NaturalTagRun w C r G K z x T) : S = T := by
  have e := stepInduction H hw (WalkStageEqual S T) (walkStageEqualF 1 2 0)
    (push S fun _ => T) (by intros; simp only [walkStageEqualS,push])
    (by
      intro n _ nz y v sy tv
      have e := emptyEq H nz zz
      subst n
      exact unique gs ((s.2.1 y).mp sy) ((t.2.1 v).mp tv))
    (by
      intro k n kw _ kn ih y v sy tv
      obtain ⟨b,kb⟩ := total s.1 kw
      obtain ⟨c,kc⟩ := total t.1 kw
      have e := ih b c kb kc
      subst c
      exact unique gt (s.2.2 k n b y kn kb sy) (t.2.2 k n b v kn kc tv))
  refine graphValUnique H s.1 t.1 fun i y => ⟨?_,?_⟩
  · intro iy
    have iw := (typed s.1 iy).1
    obtain ⟨v,iv⟩ := total t.1 iw
    exact (e i iw y v iy iv).symm ▸ iv
  · intro iy
    have iw := (typed t.1 iy).1
    obtain ⟨v,iv⟩ := total s.1 iw
    exact (e i iw v y iv iy) ▸ iv

def BankedNaturalTag (w C G K z p T : V) : Prop :=
  ∃ r x g h, pair p r x ∧ val G r g ∧ val K r h ∧ NaturalTagRun w C r g h z x T

def bankedNaturalTagF (w C G K z p T : Nat) : F :=
  ex <| ex <| ex <| ex <| both (pairF (p+4) 3 2) <|
    both (valF (G+4) 3 1) (both (valF (K+4) 3 0)
      (naturalTagRunF (w+4) (C+4) 3 1 0 (z+4) 2 (T+4)))

theorem bankedNaturalTagS (s : Nat → V) (w C G K z p T : Nat) :
    sat (bankedNaturalTagF w C G K z p T) s ↔ BankedNaturalTag
      (s w) (s C) (s G) (s K) (s z) (s p) (s T) := by
  simp only [bankedNaturalTagF,BankedNaturalTag,exS,andS,pairS,valS,naturalTagRunS,push]

/-- One actual input graph holds every natural-tag reader on each
code at every rank. Values use the same frozen binary tag bank;
different choices of a stage witness cannot change its output. -/
theorem actualNaturalTagBank (H : ZF V) {w a L C E Q G K z : V}
    (hw : omega w) (zw : z ∈ w) (zz : void z) (tw : tower w a L C E Q)
    (gG : fam G (fun r => le r a)) (gK : fam K (fun r => le r a))
    (tags : ∀ r g h, val G r g → val K r h → BinaryRankTags C E r g h) :
    ∃ J, fam J (RankedCode C a) ∧
      ∀ p T, val J p T ↔ RankedCode C a p ∧ BankedNaturalTag w C G K z p T := by
  refine makeGraph H (rankedCodeSet H C a) (BankedNaturalTag w C G K z)
    (ex (both (pairF 1 2 0) (bankedNaturalTagF 3 4 5 6 7 2 0)))
    (push w (push C (push G (push K fun _ => z))))
    (by intros; simp only [exS,andS,pairS,bankedNaturalTagS,push])
    (fun _ _ _ _ => trivial) ?_
  rintro p ⟨r,x,ra,cx,px⟩
  obtain ⟨g,rg⟩ := total gG ra
  obtain ⟨h,rh⟩ := total gK ra
  have tag := tags r g h rg rh
  obtain ⟨T,hT⟩ := actualNaturalTagRun H hw zw zz tw ra tag cx
  refine ⟨T,fun t => ⟨?_,fun e => ⟨r,x,g,h,px,rg,rh,e.symm ▸ hT⟩⟩⟩
  rintro ⟨r',x',g',h',px',rg',rh',ht⟩
  obtain ⟨e,e'⟩ := pairInj px' px
  subst r'; subst x'
  have e := unique gG rg' rg
  have e' := unique gK rh' rh
  subst g'; subst h'
  exact naturalTagRunUnique H hw zz tag.second tag.first ht hT

theorem naturalTagBankValueExact (H : ZF V) {w a L C E Q G K z J r x y p q S T n m u v : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ra : le r a) (zz : void z) (gG : fam G (fun r => le r a)) (gK : fam K (fun r => le r a))
    (tags : ∀ r g h, val G r g → val K r h → BinaryRankTags C E r g h)
    (bank : ∀ p T, val J p T ↔ RankedCode C a p ∧ BankedNaturalTag w C G K z p T)
    (px : pair p r x) (qy : pair q r y) (pS : val J p S) (qT : val J q T)
    (nu : val S n u) (mv : val T m v) :
    rel E r u v ↔ n = m ∧ rel E r x y := by
  obtain ⟨r',x',g,h,px',rg,rh,hS⟩ := ((bank p S).mp pS).2
  obtain ⟨r'',y',g',h',qy',rg',rh',hT⟩ := ((bank q T).mp qT).2
  obtain ⟨e,e'⟩ := pairInj px' px
  subst r'; subst x'
  obtain ⟨e,e'⟩ := pairInj qy' qy
  subst r''; subst y'
  have e := unique gG rg' rg
  have e' := unique gK rh' rh
  subst g'; subst h'
  exact naturalTagReadExact H hw ha lad tw ra zz (tags r g h rg rh) hS hT n
    (typed hS.1 nu).1 m u v (typed hT.1 mv).1 nu mv

end IU4102.Native

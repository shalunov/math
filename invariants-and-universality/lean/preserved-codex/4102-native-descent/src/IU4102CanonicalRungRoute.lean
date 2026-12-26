import IU4102CrossQuotient
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def CanonicalRungRoute (w L i M D z K : V) : Prop :=
  maps K w D ∧ ∀ n k, val K n k →
    ∃ R, past K n R ∧ firstOn D (LegalMessageSlot L i M z n R) k

def canonicalRungRouteF (w L i M D z K : Nat) : F :=
  both (mapsF K w D) <| .all <| .all <| .imp (valF (K+2) 1 0) <|
    ex (both (pastF (K+3) 2 0)
      (firstMessageSlotF (D+3) (L+3) (i+3) (M+3) (z+3) 2 0 1))

theorem canonicalRungRouteS (s : Nat → V) (w L i M D z K : Nat) :
    sat (canonicalRungRouteF w L i M D z K) s ↔ CanonicalRungRoute
      (s w) (s L) (s i) (s M) (s D) (s z) (s K) := by
  simp only [canonicalRungRouteF,CanonicalRungRoute,andS,mapsS,sat,valS,exS,pastS,firstMessageSlotS,push]

theorem canonicalRungRouteUnique (H : ZF V) {w L i M D z K K' : V}
    (hw : omega w) (oD : ord D)
    (a : CanonicalRungRoute w L i M D z K) (b : CanonicalRungRoute w L i M D z K') : K = K' := by
  obtain ⟨Bad,eBad⟩ := sep H w (EvalMismatch K K') (evalMismatchF 1 2 0)
    (push K fun _ => K') (by intros; simp only [evalMismatchS,push])
  have no : void Bad := by
    apply Classical.byContradiction
    intro n
    obtain ⟨i,iB,min'⟩ := H.2.1 Bad n
    obtain ⟨iw,x,y,ix,iy,xy⟩ := (eBad i).mp iB
    obtain ⟨R,r,rx⟩ := a.2 i x ix
    obtain ⟨S,s,sy⟩ := b.2 i y iy
    have eq : R = S := by
      refine pastEqualityFromValues H r s fun j ji u => ⟨?_,?_⟩
      · intro ju
        have jw := (omegaOrd H hw).1 i iw j ji
        obtain ⟨v,jv⟩ := total b.1 jw
        have eq : u = v := Classical.byContradiction fun e =>
          min' j ji ((eBad j).mpr ⟨jw,u,v,ju,jv,e⟩)
        exact eq.symm ▸ jv
      · intro ju
        have jw := (omegaOrd H hw).1 i iw j ji
        obtain ⟨v,jv⟩ := total a.1 jw
        have eq : v = u := Classical.byContradiction fun e =>
          min' j ji ((eBad j).mpr ⟨jw,v,u,jv,ju,e⟩)
        exact eq ▸ jv
    subst S
    exact xy (firstUnique H oD rx sy)
  refine graphValUnique H a.1 b.1 fun i x => ⟨?_,?_⟩
  · intro ix
    have iw := (typed a.1 ix).1
    obtain ⟨y,iy⟩ := total b.1 iw
    have e : x = y := Classical.byContradiction fun e => no i ((eBad i).mpr ⟨iw,x,y,ix,iy,e⟩)
    exact e.symm ▸ iy
  · intro ix
    have iw := (typed b.1 ix).1
    obtain ⟨y,iy⟩ := total a.1 iw
    have e : y = x := Classical.byContradiction fun e => no i ((eBad i).mpr ⟨iw,y,x,iy,ix,e⟩)
    exact e ▸ iy

theorem canonicalRungRouteInj (H : ZF V) {w L i M D z K : V}
    (hw : omega w) (a : CanonicalRungRoute w L i M D z K) : inj K := by
  have strict (n m k l : V) (nk : val K n k) (ml : val K m l) (nm : n ∈ m) : k ∈ l := by
    obtain ⟨R,r,rl⟩ := a.2 m l ml
    exact rl.2.1.2.2 n k ((valPast r).mpr ⟨nm,nk⟩)
  intro n m k nk mk
  rcases comparable H (omegaOrd H hw) (typed a.1 nk).1 (typed a.1 mk).1 with (e|e)|e
  · exact (noSelfMem H k (strict n m k k nk mk e)).elim
  · exact e
  · exact (noSelfMem H k (strict m n k k mk nk e)).elim

theorem canonicalRungRouteHigh {w L i M D z K n k t : V}
    (a : CanonicalRungRoute w L i M D z K) (nk : val K n k) (nt : val M n t) :
    ∃ r, rel L i k r ∧ le t r := by
  obtain ⟨_,_,rl⟩ := a.2 n k nk
  exact rl.2.1.2.1 t nt

theorem legalMessageSlotLadderEq {L L' a M d n R k : V}
    (e : ∀ k r, rel L a k r ↔ rel L' a k r) :
    LegalMessageSlot L a M d n R k ↔ LegalMessageSlot L' a M d n R k := by
  simp only [LegalMessageSlot,e]

theorem actualCanonicalRungRoute (H : ZF V)
    {w a i L C E Q M D z : V} (hw : omega w) (ha : ord a) (ia : le i a) (li : lim i)
    (lad : ladder w a L) (tw : tower w a L C E Q) (oD : ord D)
    (dom : ∀ n, n ∈ D ↔ LadderDomain L i n) (later : ∀ d, d ∈ D → ∃ k, k ∈ D ∧ d ∈ k)
    (gM : maps M w i) (zd : z ∈ D) :
    ∃ K, CanonicalRungRoute w L i M D z K := by
  obtain ⟨L',C',E',Q',lad',_,l',_,_,_⟩ := actualInitialTower H ha ia tw lad
  have leq (k r : V) := l' i k r (.inr rfl)
  have dom' (k : V) : k ∈ D ↔ LadderDomain L' i k :=
    (dom k).trans (exists_congr fun r => (leq k r).symm)
  obtain ⟨K,gK,rec⟩ := play H (omegaOrd H hw) (fun n R k => firstOn D (LegalMessageSlot L i M z n R) k)
    (firstMessageSlotF 3 4 5 6 7 2 1 0) (push D (push L (push i (push M fun _ => z))))
    (by intros; simp only [firstMessageSlotS,push]) (by
      intro n nw R gR
      obtain ⟨k,kd,hk⟩ := legalMessageSlotInAnyOrdinal H hw (leOrd ha ia) li lad' oD dom' later gM zd nw gR
      obtain ⟨l,hl⟩ := firstExists H oD (LegalMessageSlot L i M z n R)
        (legalMessageSlotF 1 2 3 4 5 6 0) (push L (push i (push M (push z (push n fun _ => R)))))
        (by intros; simp only [legalMessageSlotS,push]) ⟨k,kd,(legalMessageSlotLadderEq leq).mp hk⟩
      exact ⟨l,hl.1,fun x _ => ⟨fun h => firstUnique H oD h hl,fun e => e.symm ▸ hl⟩⟩)
  refine ⟨K,gK,?_⟩
  intro n k nk
  obtain ⟨R,r⟩ := pastExists H K n
  exact ⟨R,r,rec n (typed gK nk).1 R r k nk⟩

end IU4102.Native

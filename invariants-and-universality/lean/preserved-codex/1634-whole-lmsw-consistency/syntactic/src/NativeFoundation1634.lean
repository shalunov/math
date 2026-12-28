import QuotientSchemes1634
import CohenQuotientFoundation16410

/-! Foundation on the same product quotient, using the ground
three-edge descent lemma for Kuratowski name entries. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1634.Native
open IU16410 (ZFCModel)
open IU16410.ZFCModel IU11121.Forcing IU16410.CohenRealization.BinaryNames
variable {V : ZFCModel.{0}} {P : Poset V} {G : Set V.obj}

def minimalAt (P : Poset V) (a p : V.obj) :=
  ∃ x, InName P p x a ∧ ∀ q y, Refines P q p → Entry P q y x → ¬InName P q y a

theorem minimalDP (c : Coded V P) (a : V.obj) : DP (singleC V) (minimalAt P a) := by
  apply DP.some
  apply DP.both (inNameDP c (DF.input _).up (DF.here _) (DF.const _ a))
  apply DP.every
  apply DP.every
  apply DP.imp (refinesDP c (DF.here _).up (DF.input _).up.up.up)
  apply DP.imp (entryDP c (DF.here _).up (DF.here _) (DF.here _).up.up)
  exact (inNameDP c (DF.here _).up (DF.here _) (DF.const _ a)).neg

theorem refine_minimal (c : Coded V P) {a p x : V.obj} (hp : P.valid p)
    (e : Entry P p x a) : ∃ q, Refines P q p ∧ minimalAt P a q := by
  obtain ⟨D,tr,ha⟩ := IU16410.CohenRealization.ground_transitive_cover V a
  obtain ⟨S,s⟩ := V.defineSet D (fun z => ∃ q, Refines P q p ∧ InName P q z a)
    (by
      apply DP.some
      exact (refinesDP c (DF.here _) (DF.const _ p)).both
        (inNameDP c (DF.here _) (DF.input _).up (DF.const _ a)))
  have ne : V.mem x S := (s _).mpr ⟨child tr ha e,p,self hp,x,e,.same _ _⟩
  obtain ⟨b,hb,min⟩ := raw_name_minimal tr (B:=S) (fun _ h => ((s _).mp h).1) ⟨x,ne⟩
  obtain ⟨bd,q,l,m⟩ := (s _).mp hb
  refine ⟨q,l,b,m,?_⟩
  intro r y k f u
  apply min y ((s _).mpr ⟨child tr bd f,r,k.trans l,u⟩)
  obtain ⟨t,_,i⟩ := f
  exact ⟨_,V.singleton y,i,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
    (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

theorem empty_spec (g : Generic P G) (x : g.Domain) : ¬g.mem x (g.name V.empty) := by
  intro e
  obtain ⟨_,_,_,h,_⟩ := (g.members _ _).mp e
  exact V.laws.empty_spec _ h

theorem foundation (c : Coded V P) (g : Generic P G) (a : g.Domain)
    (ne : a ≠ g.name V.empty) :
    ∃ b, g.mem b a ∧ ∀ x, g.mem x b → ¬g.mem x a := by
  obtain ⟨a,rfl⟩ := (readback g).2.1 a
  have ex : ∃ x, g.mem x (g.name a) := by
    by_contra h
    exact ne (extensional c g _ _ fun x =>
      ⟨fun m => (h ⟨x,m⟩).elim,fun m => (empty_spec g _ m).elim⟩)
  obtain ⟨x,h⟩ := ex
  obtain ⟨y,p,hp,e,_⟩ := (g.members _ _).mp h
  obtain ⟨q,hq,b,m,min⟩ := g.meet_below hp (ground_decides c g (minimalDP c a))
    (fun q k => refine_minimal c k.1 ⟨p,k,e⟩)
  refine ⟨g.name b,show Member P G b a from ⟨q,hq,m⟩,?_⟩
  intro z hz
  obtain ⟨u,t,ht,f,rfl⟩ := (g.members _ _).mp hz
  intro k
  obtain ⟨w,hw,n⟩ := (show Member P G u a from k)
  obtain ⟨i,hi,l,r⟩ := g.directed q hq t ht
  obtain ⟨j,_,v,o⟩ := g.directed i hi w hw
  exact min j u (v.trans l) ⟨t,v.trans r,f⟩ (n.mono o)

end IU1634.Native

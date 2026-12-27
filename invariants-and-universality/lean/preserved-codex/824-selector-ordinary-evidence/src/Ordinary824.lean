import BasicPreimages824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open IU16410
namespace Brief824.Ordinary
open Indexed UnionCode
universe u
variable {M : Sets.{u}} (h : ZF M)

def eventually (M : Sets.{u}) (P : M.obj → Prop) :=
  ∃ b, real M b ∧ ∀ x, real M x → Abacus.computes M b x → P x
def closedIdeal (M : Sets.{u}) (P : M.obj → Prop) :=
  (∃ r, real M r ∧ P r) ∧
  (∀ r s, real M r → real M s → Abacus.computes M r s → P s → P r) ∧
  (∀ r s, real M r → real M s → P r → P s →
    ∃ t, real M t ∧ P t ∧ Abacus.computes M r t ∧ Abacus.computes M s t)
def test (q x r : M.obj) := accepts (decode h q) x r (zero h)
def assertion :=
  (∀ q, Borel h q → (∀ x, real M x → closedIdeal M (test h q x)) →
    (∀ r, real M r → eventually M (fun x => test h q x r)) →
    eventually M (fun x => test h q x x)) ∧
  (∀ f, Word.allBasic h f →
    (∀ r, real M r → eventually M (fun x => Abacus.computes M r (M.app f x))) →
    eventually M (fun x => Abacus.computes M x (M.app f x)))

include h in
theorem eventually_iff {P Q : M.obj → Prop} (e : ∀ x, real M x → (P x ↔ Q x)) :
    eventually M P ↔ cone M Q := by
  constructor
  · rintro ⟨b,rb,a⟩
    exact ⟨b,rb,fun x rx t => (e x rx).mp (a x rx ((Abacus.computes_iff h rx).mpr t))⟩
  · rintro ⟨b,rb,a⟩
    exact ⟨b,rb,fun x rx t => (e x rx).mpr (a x rx ((Abacus.computes_iff h rx).mp t))⟩

include h in
theorem ideal_iff {P : M.obj → Prop} {p x : M.obj}
    (e : ∀ r, real M r → (P r ↔ I M p x r)) :
    closedIdeal M P ↔ ideal M p x := by
  constructor
  · rintro ⟨⟨r,rr,a⟩,d,b⟩
    refine ⟨⟨r,rr,(e _ rr).mp a⟩,fun i j ri rj t m =>
      (e _ ri).mp (d _ _ ri rj ((Abacus.computes_iff h rj).mpr t) ((e _ rj).mpr m)),?_⟩
    intro i j ri rj mi mj
    obtain ⟨s,rs,ms,ti,tj⟩ := b i j ri rj ((e _ ri).mpr mi) ((e _ rj).mpr mj)
    exact ⟨s,rs,(e _ rs).mp ms,(Abacus.computes_iff h rs).mp ti,(Abacus.computes_iff h rs).mp tj⟩
  · rintro ⟨⟨r,rr,a⟩,d,b⟩
    refine ⟨⟨r,rr,(e _ rr).mpr a⟩,fun i j ri rj t m =>
      (e _ ri).mpr (d _ _ ri rj ((Abacus.computes_iff h rj).mp t) ((e _ rj).mp m)),?_⟩
    intro i j ri rj mi mj
    obtain ⟨s,rs,ms,ti,tj⟩ := b i j ri rj ((e _ ri).mp mi) ((e _ rj).mp mj)
    exact ⟨s,rs,(e _ rs).mpr ms,(Abacus.computes_iff h rs).mpr ti,(Abacus.computes_iff h rs).mpr tj⟩

theorem assertion_iff : assertion h ↔
    (∀ p, code M p → (∀ x, real M x → ideal M p x) →
      (∀ r, real M r → cone M (fun x => I M p x r)) →
      cone M (fun x => I M p x x)) ∧
    (∀ f, codedMap M f →
      (∀ r, real M r → cone M (fun x => tle M r (M.app f x))) →
      cone M (fun x => tle M x (M.app f x))) := by
  constructor
  · rintro ⟨a,d⟩
    constructor
    · intro p cp ip ep
      obtain ⟨q,b,e⟩ := to_plain h cp
      have u : ∀ x y, real M x → real M y → (test h q x y ↔ I M p x y) :=
        fun x y rx ry => e x y rx ry (zero h)
      apply (eventually_iff h (fun x rx => u x x rx rx)).mp
      exact a q b (fun x rx => (ideal_iff h (fun r rr => u _ _ rx rr)).mpr (ip x rx))
        (fun r rr => (eventually_iff h (fun x rx => u x r rx rr)).mpr (ep r rr))
    · intro f cf ef
      have b := (Word.allBasic_iff h f).mpr cf
      apply (eventually_iff h (fun x rx => Abacus.computes_iff (x := x) h (Word.image b.1 rx))).mp
      exact d f b fun r rr => (eventually_iff h
        (fun _ rx => Abacus.computes_iff (x := r) h (Word.image b.1 rx))).mpr (ef r rr)
  · rintro ⟨a,d⟩
    constructor
    · intro q b iq eq
      obtain ⟨p,cp,e⟩ := compile h (stored_decode h b.1.1) b.1.2
      have u : ∀ x y, real M x → real M y → (test h q x y ↔ I M p x y) :=
        fun x y rx ry => (e x y rx ry).2 (zero h)
      apply (eventually_iff h (fun x rx => u x x rx rx)).mpr
      exact a p cp (fun x rx => (ideal_iff h (fun r rr => u _ _ rx rr)).mp (iq x rx))
        (fun r rr => (eventually_iff h (fun x rx => u x r rx rr)).mp (eq r rr))
    · intro f b ef
      apply (eventually_iff h (fun x rx => Abacus.computes_iff (x := x) h (Word.image b.1 rx))).mpr
      exact d f ((Word.allBasic_iff h f).mp b) fun r rr => (eventually_iff h
        (fun _ rx => Abacus.computes_iff (x := r) h (Word.image b.1 rx))).mp (ef r rr)

/-- Extensional equivalence of two complete statements. Neither side
is used as an assumption of a purported proof of the corollary. -/
theorem statement_iff :
    (∀ A : Sets.{u}, ∀ z : ZF A, assertion z) ↔ Corollary824.{u} :=
  forall_congr' fun _ => forall_congr' fun z => assertion_iff z
end Brief824.Ordinary

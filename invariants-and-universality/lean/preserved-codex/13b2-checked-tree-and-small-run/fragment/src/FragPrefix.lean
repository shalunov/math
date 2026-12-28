import FragCodec
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

variable {s t l n J K : V.obj} {W : Stock V}

def OldPrefix (V : ZFCModel.{0}) (s l t n : V.obj) :=
  V.sub l n ∧ ∀ i, V.mem i l → ∀ x, V.mem x (C V) → ∀ v,
    Out V V.omega (C V) s i x v ↔ Out V V.omega (C V) t i x v

theorem prefix_iff (hs : V.mem s W.stems) (a : V.mem l V.omega) (b : V.mem n V.omega)
    (u : Span V V.omega (C V) s l) (v : Span V V.omega (C V) t n) :
    V.sub s t ↔ OldPrefix V s l t n := by
  constructor
  · intro h
    have inc (i x w) (e : Out V V.omega (C V) s i x w) : Out V V.omega (C V) t i x w := by
      obtain ⟨z,k,d,y,m,r,o⟩ := e
      exact ⟨z,k,d,y,m,h _ r,o⟩
    constructor
    · intro i m
      obtain ⟨k,d,p⟩ := u.1 _ m
      obtain ⟨w,z,r,_⟩ := p.2.1 _ (zero_real V) (fun _ e => (V.laws.empty_spec _ e).elim)
      exact v.2 _ (V.omega_ord.1 _ a _ m) _ d _ (zero_real V) _ z (h _ r)
    intro i m x _ w
    refine ⟨inc _ _ _,?_⟩
    intro e
    obtain ⟨k,d,p⟩ := u.1 _ m
    obtain ⟨y,r,_,_⟩ := term_total p d x
    have eq := out_unique (s := t) ⟨n,b,v⟩ (V.omega_ord.1 _ a _ m) (inc _ _ _ r) e
    exact eq ▸ r
  intro h z hz
  obtain ⟨i,k,x,y,p,q,r,w,rfl⟩ := (W.table _).mp (((W.stemsets _).mp hs).1 _ hz)
  have m := u.2 _ p _ q _ r _ w hz
  obtain ⟨j,d,e⟩ := u.1 _ m
  obtain ⟨o,c,g⟩ := v.1 _ (h.1 _ m)
  obtain ⟨f,l',_⟩ := term_graph d e
  have lt : GraphOf V t i f := ⟨l'.1,fun x hx y =>
    (l'.2 x hx y).trans (h.2 i m x hx y)⟩
  exact ((term_extensional d c e g l' lt).2 _ _ _ q r w).mp hz

theorem active_span (s₀ : Span V V.omega (C V) s l) (m : V.mem i V.omega) :
    Active V V.omega (C V) s i x ↔ V.mem i l := by
  constructor
  · rintro ⟨v,_,h,k,g,z,w,o,_⟩
    exact s₀.2 i m k g z w v h o
  intro p
  obtain ⟨k,g,e⟩ := s₀.1 _ p
  obtain ⟨v,b,_⟩ := term_total e g x
  exact ⟨_,b.1,b⟩

theorem comparison (ht : V.mem t W.stems) (a : V.mem l V.omega) (b : V.mem n V.omega)
    (u : Span V V.omega (C V) s l) (v : Span V V.omega (C V) t n) :
    Compare V V.omega (C V) f s J t K ↔
    OldPrefix V t n s l ∧ V.sub K J ∧ ∀ x, V.mem x K → ∃ y, V.mem y (C V) ∧
      V.atPair f x y ∧ ∀ i, V.mem i l → ¬V.mem i n → ∀ w,
        Out V V.omega (C V) s i x w → MatchesWord V y w i := by
  rw [← prefix_iff (W := W) ht b a v u]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun x => imp_congr_right fun _ => exists_congr fun y =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro e i m z w r
    have p := V.omega_ord.1 _ a _ m
    exact e _ p (mt (active_span v p).mp z) _ r.1 r
  intro e i m z w k r
  exact e _ ((active_span u m).mp ⟨_,k,r⟩) (mt (active_span v m).mpr z) _ r

end IU13B2.Dyadic.Fragment

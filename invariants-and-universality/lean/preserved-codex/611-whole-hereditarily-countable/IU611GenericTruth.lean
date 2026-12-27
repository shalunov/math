import IU611ForceTable

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

structure Meets (M : Sets.{u}) (g : M.obj) (A : M.obj → Prop) : Prop where
  up : ∀ {p q}, M.mem p g → M.mem q g → A p → M.sub p q → A q
  joint : ∀ {p q}, M.mem p g → M.mem q g → A p → A q →
    ∃ r, M.mem r g ∧ A r ∧ M.sub r p ∧ M.sub r q
  dense : ∀ d, Dense M g d → ∃ p, M.mem p d ∧ A p

def Hit (M : Sets.{u}) (g : M.obj) (A B : M.obj → Prop) :=
  ∃ p, M.mem p g ∧ A p ∧ B p

theorem avoidDense {A : M.obj → Prop} (g : M.obj) (d : L.D (Context.base M) A) :
    ∃ b, Dense M g b ∧ ∀ p, M.mem p b →
      (∃ r, M.mem r g ∧ M.sub p r ∧ A r) ∨ Opposes M g p A := by
  obtain ⟨b,h⟩ := separate g (P:=fun p =>
    (∃ r, M.mem r g ∧ M.sub p r ∧ A r) ∨ Opposes M g p A)
    (by unfold Opposes;repeat' first | apply one d.unary | foStep)
  refine ⟨_,⟨fun _ e => ((h _).mp e).1,?_⟩,fun _ e => ((h _).mp e).2⟩
  intro p hp
  by_cases v : ∃ q r, M.mem q g ∧ M.sub q p ∧ M.mem r g ∧ M.sub q r ∧ A r
  · obtain ⟨_,_,hq,sub,hr,s,a⟩ := v
    exact ⟨_,(h _).mpr ⟨hq,.inl ⟨_,hr,s,a⟩⟩,sub⟩
  exact ⟨_,(h _).mpr ⟨hp,.inr (fun q hq s r hr b a => v ⟨_,_,hq,s,hr,b,a⟩)⟩,fun _ e => e⟩

theorem negHit {A B : M.obj → Prop} (h : Meets M g A) (d : L.D (Context.base M) B) :
    Hit M g A (fun p => Opposes M g p B) ↔ ¬ Hit M g A B := by
  constructor
  · rintro ⟨_,hp,a,k⟩ ⟨_,hq,b,v⟩
    obtain ⟨_,hr,_,s,t⟩ := h.joint hp hq a b
    exact k _ hr s _ hq t v
  intro ne
  obtain ⟨_,l,w⟩ := avoidDense g d
  obtain ⟨_,e,t⟩ := h.dense _ l
  have hp := l.1 _ e
  exact ⟨_,hp,t,(w _ e).resolve_left (fun ⟨_,hr,s,a⟩ => ne ⟨_,hr,h.up hp hr t s,a⟩)⟩

def Visits (J : Inclusion N M) (f : M.obj) (p : N.obj) :=
  ∃ i, M.mem i M.omega ∧ M.sub (M.app f i) (J.up p)

omit z zn in
theorem visitsUp (hf : Visits J f P) (e : N.sub P Q) : Visits J f Q := by
  obtain ⟨_,hi,l⟩ := hf
  exact ⟨_,hi,fun _ w => J.sub.mpr e _ (l _ w)⟩

omit zn in
theorem chainMeets (b : AllDense N G H)
    (ch : GenericChain M (J.up G) (J.up H) p f) : Meets N G (Visits J f) := by
  refine ⟨fun _ _ w e => visitsUp w e,?_,?_⟩
  · rintro P Q _ _ ⟨i,hi,a⟩ ⟨j,hj,d⟩
    have u : ∃ k, M.mem k M.omega ∧ M.sub (M.app f k) (J.up P) ∧ M.sub (M.app f k) (J.up Q) := by
      rcases (omegaOrdinal M).2.2 _ _ hi hj with rfl|e|e
      · exact ⟨_,hi,a,d⟩
      · exact ⟨_,hj,fun _ m => a _ (chainBelow ch hj (.inl e) _ m),d⟩
      exact ⟨_,hi,a,fun _ m => d _ (chainBelow ch hi (.inl e) _ m)⟩
    obtain ⟨k,hk,l,t⟩ := u
    obtain ⟨w,hw,e⟩ := (J.members _ _).mp (ch.1.2 _ hk).1
    rw [←e] at l t
    exact ⟨_,hw,⟨k,hk,by rw [e];exact fun _ m => m⟩,J.sub.mp l,J.sub.mp t⟩
  intro D hd
  obtain ⟨_,_,hi,k,h⟩ := meetLocal J b ch hd
  exact ⟨_,h,_,hi,by rw [(val (graph ch.1) k).2];exact fun _ m => m⟩

end IU611.Fusion

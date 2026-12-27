import N8111Family

/-! Finite negative lifts for the fixed Zero-side announcement. No witness is inferred from entry on a finite history. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
open Negative
universe u
variable {M : Model.{u}} {T : Tree M} {k : N M}
variable {P B F X G W a Q h s t w z f : M.obj} {c : ClosedPayoff T P}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4900

theorem negative_finite_lift (o : Fixed.FixedOffer c k s h z a Q w f B F X G t W)
    (matched : Fixed.Matched k h a) (v : M.mem h W)
    (miss : ∃ i : N M, finish k ≤ i ∧ i ≤ depth T h ∧ M.mem (cut h i) (missing T P)) :
    ∃ (m : N M) (b I J : M.obj),
      finish k ≤ m ∧ m ≤ depth T h ∧ b = cut h m ∧ M.mem b W ∧
      M.mem b (missing T P) ∧
      (∀ i : N M, finish k ≤ i → i < m → ¬M.mem (cut h i) (missing T P)) ∧
      Failure T P Q (cut h (finish k)) (residual T T.nodes b) ∧
      Family c k s z a Q w f m b I J ∧
      M.mem h (cone T b) ∧ read M I h = m.v ∧
      Lifted c k s z a Q w f m b h (read M J h) ∧
      (∀ y, M.mem y T.nodes → Below T h y → Negative.Extends T P k J m b h y) := by
  have av : Available T P k h := miss
  obtain ⟨d,l,r⟩ := begin_at o matched v av
  have u := o.guarded.pruned.sub _ v
  have e := (mem_cone _ _ _).mpr ⟨u,l⟩
  have g := r.family
  have a' := g.lookup h e
  obtain ⟨j,b,h',ear⟩ := (first_iff av _).mp rfl
  exact ⟨_,_,_,_,j,b,rfl,d,h',ear,a'.failure,g,e,g.index_get _ e,a',
    fun y p q => g.coherent _ e y p q⟩

/-- Choose the actual published offer before testing for a finite missing
prefix. On success the graph has the same fixed short history and tree. -/
theorem fixed_negative_client (c : ClosedPayoff T P) (ac : Brief824.Relative.choice M.toSets)
    (v : Strategy (arena c k) True s) (u : M.mem h T.nodes) (l : reply k ≤ depth T h) :
    ∃ z a Q w f B F X G t W, Fixed.FixedOffer c k s h z a Q w f B F X G t W ∧
      (Fixed.Matched k h a → M.mem h W → Available T P k h →
        ∃ m b I J, M.mem b W ∧ Family c k s z a Q w f m b I J ∧
          M.mem h (cone T b) ∧ Lifted c k s z a Q w f m b h (read M J h)) := by
  obtain ⟨z,a,Q,w,f,B,F,X,G,t,W,o,_⟩ := fixed_announcement c ac v u l
  refine ⟨z,a,Q,w,f,B,F,X,G,t,W,o,?_⟩
  intro x y d
  obtain ⟨m,b,I,J,_,_,_,e,_,_,_,g,p,_,r,_⟩ := negative_finite_lift o x y d
  exact ⟨m,b,I,J,e,g,p,r⟩

end IU8111DC.TreeGame.Challenge

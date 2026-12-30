import RelaySquareModulus
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem borelOn.pull {T : V.obj → Prop} (z : borelOn V X T A) (m : V.Map f (C V) X)
    (o : ∀ B U, T B → V.sub B X ∧ (Pulls V (C V) f B U → COpen V U))
    (e : Pulls V (C V) f A Y) : BorelC V Y := by
  refine ⟨fun _ t => ((e _).mp t).1,?_⟩
  intro S h
  obtain ⟨R,r⟩ := V.cut (V.power X) (push (C V) (push f (V.env S)))
    (fun s => Accepts V (s 1) (s 2) (s 3) (s 0)) (by unfold Accepts Pulls; int16410)
  have w (B) : V.mem B R ↔ V.sub B X ∧ Accepts V (C V) f S B :=
    (r _).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)
  have op (B) (a : T B) : V.mem B R := by
    obtain ⟨U,u⟩ := inverse V (C V) f B
    exact (w _).mpr ⟨(o _ U a).1,_,h.2.1 _ ((o _ U a).2 u),u⟩
  have s : sigmaOn V X R := by
    refine ⟨fun _ b => ((r _).mp b).1,?_,?_,?_⟩
    · intro B D a t
      obtain ⟨_,_,b,p⟩ := (w _).mp a
      obtain ⟨U,y⟩ := inverse V (C V) f D
      refine (w _).mpr ⟨fun _ j => ((t _).mp j).1,U,h.2.2.1 _ _ b ?_,y⟩
      intro x
      rw [(pulls_iff m).mp y,t,(pulls_iff m).mp p]
      exact and_congr_right fun a => by rw [and_iff_right (m.2 _ a).1,and_iff_right a]
    · intro B D U a d t
      obtain ⟨l,_,b,p⟩ := (w _).mp a
      obtain ⟨_,_,i,j⟩ := (w _).mp d
      obtain ⟨Z,y⟩ := inverse V (C V) f U
      refine (w _).mpr ⟨fun _ b => l _ ((t _).mp b).1,Z,h.2.2.2.1 _ _ _ b i ?_,y⟩
      intro x
      rw [(pulls_iff m).mp y,t,(pulls_iff m).mp p,(pulls_iff m).mp j]
      tauto
    intro F U a t
    obtain ⟨_,q⟩ := V.relate V.omega S (push F (push (C V) (V.env f)))
      (fun s => ∃ B, V.atPair (s 2) (s 0) B ∧ Pulls V (s 3) (s 4) B (s 1))
      (by unfold Pulls; int16410)
    change V.Rel V.omega S _ (fun i D => ∃ B, V.atPair F i B ∧ Pulls V (C V) f B D) at q
    obtain ⟨g,d,j⟩ := select q (fun _ k => by
      obtain ⟨_,_,b,p⟩ := (w _).mp (a.2 _ k).1
      exact ⟨_,b,_,(a.2 _ k).2,p⟩)
    obtain ⟨B,y⟩ := inverse V (C V) f U
    have g₀ : V.Map g V.omega (V.power (C V)) :=
      ⟨d.1,fun _ b => ⟨h.1 _ (d.2 _ b).1,(d.2 _ b).2⟩⟩
    refine (w _).mpr ⟨?_,B,h.2.2.2.2 _ _ ⟨g₀,fun _ b => (d.2 _ b).1⟩ ?_,y⟩
    · intro x b
      obtain ⟨_,i,l⟩ := (t _).mp b
      exact ((w _).mp (a.2 _ i).1).1 _ l
    intro x
    rw [(pulls_iff m).mp y,t]
    constructor
    · rintro ⟨p,i,k,b⟩
      obtain ⟨_,l,n⟩ := j _ k
      exact ⟨_,k,((pulls_iff m).mp n _).mpr ⟨p,(map_at a l) ▸ b⟩⟩
    rintro ⟨i,k,b⟩
    obtain ⟨_,l,n⟩ := j _ k
    obtain ⟨u,v⟩ := ((pulls_iff m).mp n _).mp b
    exact ⟨u,i,k,by rwa [map_at a l]⟩
  obtain ⟨_,_,b,p⟩ := (w _).mp (z.2 _ s op)
  have eq := V.laws.ext _ _ fun x => (p x).trans (e x).symm
  exact eq ▸ b

end IU13B2.Dyadic.InternalTree.Loom

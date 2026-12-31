import MartinLR.Recovery.Lusin
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading Listing.Lottery.Shift
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

def Kept (U : Real M) (j : N M) (h : Real M) := ¬OpenAt U j h

theorem lusin_test (ad : AD M) (d : ChoiceDef M F) (g : ChoiceDef M G)
    (h : ∀ j, Thin (G j) (S (S j))) :
    ∃ U : Real M, Budget U ∧ ∀ j,
      UniformRows F (Kept U j) ∧ ∀ x, Kept U j x → ¬G j x := by
  obtain ⟨T,p⟩ := real_choice ad (fitsD d g) (fun j => piece ad d j (h j))
  obtain ⟨U,e⟩ := mark_set (fun j i => Mark (entry M T j) (S j) i)
    (markD (entryD (V.const _) (Num.norm (V.root M)).lo) (Num.norm (V.root M)).lo.s
      (Num.norm (V.root M)).hi)
  have w (j : N M) : Kept U j = (fun z => ¬OpenAt (entry M T j) (S j) z) := by
    funext z
    simp only [Kept,OpenAt,e]
  refine ⟨U,fun j m => ?_,fun j => ?_⟩
  · have v : Hit U j m = Hit (entry M T j) (S j) m := by funext i;simp only [Hit,e]
    rw [charge,v]
    exact (bound_iff _ _).mp (p j).1.1 m
  rw [w]
  exact ⟨(p j).2,fun x a b => a ((p j).1.2 x b)⟩

theorem thin_mono (a : Thin P k) (h : j ≤ k) : Thin P j := by
  obtain ⟨U,b,v⟩ := a
  obtain ⟨V,e⟩ := mark_set (fun _ i => Mark U k i)
    (markD (RV.const _) (Num.const _) (Num.norm (V.root M)).hi)
  refine ⟨V,(bound_iff _ _).mpr ?_,?_⟩
  · intro n
    have w : Hit V j n = Hit U k n := by funext z;simp only [Hit,e]
    rw [charge,w]
    exact ll (FirstJump.Coding.Internal.scale_order _ h) ((bound_iff _ _).mp b n)
  intro x u
  simpa only [OpenAt,e] using v x u

def Fail (G : N M → Real M → Prop) (j : N M) (x : Real M) :=
  ∃ i, G (plus (S (S j)) i) x

theorem failD (d : ChoiceDef M G) : ChoiceDef M (Fail G) := by
  intro Γ A i x u v
  apply D.exN
  exact d (u.s.s.up.add (Num.norm (V.last A))) v.up

theorem fail_price (ad : AD M) (d : ChoiceDef M G)
    (p : ∀ k, Thin (G k) (S k)) (j : N M) : Thin (Fail G j) (S (S j)) := by
  apply thin_sum (F:=fun i => G (plus (S (S j)) i)) ad
    (fun i => d ((Num.const _).add i))
  intro i
  rw [ps]
  exact p _

theorem good_pieces (ad : AD M) (d : ChoiceDef M F) (g : ChoiceDef M G)
    (p : ∀ k, Thin (G k) (S k)) (r : Region M P) (a : AE P) :
    ∃ U : Real M, Budget U ∧ ∀ j, UniformRows F (Kept U j) ∧
      ∀ h, Kept U j h → P h ∧ ∀ k, S (S (S j)) ≤ k → ¬G k h := by
  let T := fun j h => ¬P h ∨ Fail G (S j) h
  have v : ChoiceDef M T := fun j h => (r h).neg.or (failD g j.s h)
  obtain ⟨U,b,e⟩ := lusin_test ad d v (fun j => (a _).either (fail_price ad g p (S j)))
  refine ⟨U,b,fun j => ⟨(e j).1,fun h l => ⟨not_not.mp ?_,?_⟩⟩⟩
  · exact fun t => (e j).2 h l (.inl t)
  intro k t
  obtain ⟨i,rfl⟩ := apart t
  exact fun z => (e j).2 h l (.inr ⟨i,z⟩)
end MartinLR.Recovery.Hidden

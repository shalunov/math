import Predecessor.ModelDeadlines

/-! A first-success union can be handled without any definable selector
of certificates. It suffices that upper-test membership is definable. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal.Shifted (AE NearFull dense_cylinder random_ae)
open FirstJump.Prescribed.Internal (OneGeneric)
noncomputable section
namespace LeastPred.Internal
open Classical Computes
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A G R Z X Y : Real M} {i j k e w : N M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800

open RR.Internal.Reading RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Internal.Shifted (hundred two)
open FirstJump.Internal.Estimates (compact_union)
variable {P T : Real M → Prop} {m n a b t : N M}


variable {Q : N M → Real M → Real M → Prop} {U : N M → Real M → Prop}

def Carries (A G : Real M) (e w : N M) (Q : N M → Real M → Real M → Prop) (i : N M) :=
  ∃ T, Region M T ∧ Large w T ∧ ∀ r, T r → ∀ v z, Runs (lo e) (input A G r) v →
    Runs (lo (hi e)) (input A G r) z → Q i v z

theorem carries_of_count (d : Region M T) (l : Local n T) (y : lo w ≤ n)
    (p : Fraction w n T) (u : ∀ r, T r → ∀ v z, Runs (lo e) (input A G r) v →
      Runs (lo (hi e)) (input A G r) z → Q i v z) : Carries A G e w Q i :=
  ⟨T,d,large_of_fraction l y (m:=nine M) (monoS (zle _)) p,u⟩

/-- The sample is fixed before taking arbitrarily late test levels.
The pieces need not be presented as a sequence in M. -/
theorem upper_limsup (ad : AD M) (p : NearFull (failure A G e) w) (d : EventD Q)
    (b : ∀ i, ∃ j, i ≤ j ∧ Carries A G e w Q j) :
    ∃ x v z, Fails A G x (lo e) (lo (hi e)) (hi (hi e)) v z ∧
      ∀ i, ∃ j, i ≤ j ∧ Q j v z := by
  let F := fun i r => failure A G e r → ∃ j, i ≤ j ∧ along A G e Q j r
  have f : ChoiceDef M F := by
    intro Γ C I X i x
    apply D.imp (failureD A G (Num.const e) x)
    apply D.exN
    let j := Num.norm (V.last C)
    exact (i.up.le j).and (alongD A G e d j x.up)
  have v (i) : ∃ L, Region M L ∧ Large w L ∧ ∀ x, L x → F i x := by
    obtain ⟨j,l,T,t,a,b⟩ := b i
    exact ⟨T,t,a,fun x y h => ⟨j,l,b x y _ _ (failure_outputs h).1 (failure_outputs h).2.1⟩⟩
  obtain ⟨x,h,t⟩ := limsup_from_subsets ad (fun r => failureD A G (Num.const e) r) p f v
  refine ⟨x,_,_,failure_outputs h,?_⟩
  intro i
  obtain ⟨j,l,r⟩ := t i
  obtain ⟨m,u,z⟩ := r h
  exact ⟨m,ll l u,z⟩

theorem misses_prefix (g : OneGeneric A G) (u : EffectiveOpen A P) (h : ¬P G) :
    ∃ m, ∀ X, Agree G X m → ¬P X := by
  obtain ⟨a,B,j,f,l,t⟩ := u
  rcases g a B f l j with r|⟨m,y⟩
  · exact (h ((t G).mpr r)).elim
  exact ⟨m,fun X s b => y X s ((t X).mp b)⟩

/-- If a failure section were near-full then every late successful
union would miss an entire prefix of G. Only a local implication from a
committed cover hit to a large carried sample piece is used here. -/
theorem missing_prefixes (ad : AD M) (g : OneGeneric A G)
    (p : NearFull (failure A G e) w) (d : EventD Q)
    (ev : ∀ v z, MartinLof (join A v) z → ∃ i, ∀ j, i ≤ j → ¬ Q j v z)
    (op : ∀ i, EffectiveOpen A (U i))
    (c : ∀ i, U i G → Carries A G e w Q i) :
    ∃ i, ∀ j, i ≤ j → ∃ m, ∀ X, Agree G X m → ¬U j X := by
  obtain ⟨i,s⟩ := avoidance_window ad p d ev
  refine ⟨i,fun j l => misses_prefix g (op j) ?_⟩
  intro h
  obtain ⟨T,t,r,f⟩ := c j h
  obtain ⟨x,v,z,y,_,a,b⟩ := s j l T t r A
  exact b (f x y v z a.1 a.2.1)

/-- Generic meeting and limsup in the original order of the proof. -/
theorem generic_limsup (ad : AD M) (g : OneGeneric A G) (p : NearFull (failure A G e) w)
    (d : EventD Q) (op : ∀ i, EffectiveOpen A (U i))
    (c : ∀ i, U i G → Carries A G e w Q i)
    (a : ∀ i, ∃ j, i ≤ j ∧ ∀ t, InCyl G t → ∃ X, InCyl X t ∧ U j X) :
    ∃ x v z, Fails A G x (lo e) (lo (hi e)) (hi (hi e)) v z ∧
      ∀ i, ∃ j, i ≤ j ∧ Q j v z := by
  apply upper_limsup ad p d
  intro i
  obtain ⟨j,u,s⟩ := a i
  refine ⟨j,u,c j (byContradiction ?_)⟩
  intro h
  obtain ⟨m,v⟩ := misses_prefix g (op j) h
  obtain ⟨X,t,b⟩ := s (Cyl G m) (own G m)
  exact v X (agreeCyl t) b

end LeastPred.Internal

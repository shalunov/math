import HiddenLC.Colors
import Predecessor.ModelMeeting
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace HiddenLC.Internal
open CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}
open Listing.Path (atTime timeD)
open FirstJump.Prescribed.Internal (OneGeneric)
open Representation (indexed)
open Reading Listing.Lottery Listing.Lottery.Shift
variable {P₁ Q₁ : Real M → Prop} {x y : Γ → Real M} {K₀ : Γ → N M}
variable {L₀ : Series M} {u' v z t h l r : N M}

open FirstJump.Prescribed.Internal (repeatPC native_open possiblePC Meets Compatible instanceAt)

/-- A point meeting a family of positive requirements and generic over
the jump lies in a cylinder where each requirement is dense. -/
theorem dense_at_jump (g : OneGeneric (jump B) G) (p : Op M)
    (y : ∀ i, Hits p (graph (join B G)) i) :
    ∃ k, ∀ H, Agree G H k → OneGeneric B H → ∀ i, Hits p (graph (join B H)) i := by
  let E := fun z => Cert B p (lo z) (hi (hi z)) (lo (hi z))
  have a : Check (bit B) E := by
    apply ((cert_check B p).pre (ident.left.pair (ident.right.right.pair ident.right.left))).congr
    simp only [E,lo_cp,hi_cp,implies_true]
  have em (Y i) : Meets (instanceAt E i) Y ↔ Hits p (graph (join B Y)) i := by
    rw [cert_spec]
    simp only [Meets,instanceAt,E,lo_cp,hi_cp]
    exact ⟨fun ⟨_,_,x,y⟩ => ⟨_,_,y,x⟩,fun ⟨_,_,y,x⟩ => ⟨_,_,x,y⟩⟩
  let F := fun z => ¬Compatible (instanceAt E (hi z)) (lo z)
  have b : Check (bit (jump B)) F := by
    apply ((possiblePC a).neg.pre (ident.right.pair ident.left)).congr
    simp only [F,lo_cp,hi_cp,implies_true]
  obtain ⟨W,w⟩ := represents (repeatPC b).1
  rcases g _ _ (repeatPC b) w 0 with h|⟨k,h⟩
  · obtain ⟨v,i,z,t⟩ := (native_open w _ _).mp h
    simp only [F,lo_cp,hi_cp] at t
    exact (t ⟨G,z,(em _ _).mpr (y i)⟩).elim
  refine ⟨k,fun H l d i => ?_⟩
  obtain ⟨V,v⟩ := represents (stream_pc B p).1
  rcases d _ _ (stream_pc B p) v i with t|⟨m,t⟩
  · exact (stream_spec v _ _).mp t
  apply False.elim
  apply h H l
  apply (native_open w _ _).mpr
  refine ⟨Cyl H m,i,own _ _,?_⟩
  simp only [F,lo_cp,hi_cp]
  exact fun ⟨Y,r,s⟩ => t Y (agreeCyl r) ((stream_spec v _ _).mpr ((em _ _).mp s))

def Conflict (Y : Real M) :=
  ∃ i, bit Y i = 1 ∧ ((hi i ≠ 0 ∧ bit Y (cp (lo i) 0) = 1) ∨
    (hi i ≠ 1 ∧ bit Y (cp (lo i) 1) = 1))

def HasAnswer (Y : Real M) (i : N M) :=
  (bit Y (cp (lo i) 0) = 1 ∧ (hi i = 0 → bit Y i = 1)) ∨
  (bit Y (cp (lo i) 1) = 1 ∧ (hi i = 1 → bit Y i = 1))

theorem conflict_test (p : Op M) : Test (fun _ x => Conflict (run p x)) := by
  apply Test.ex (F:=fun _ i X => bit (run p X) i = 1 ∧
    ((hi i ≠ 0 ∧ bit (run p X) (cp (lo i) 0) = 1) ∨
     (hi i ≠ 1 ∧ bit (run p X) (cp (lo i) 1) = 1)))
  exact (test_run p ident.right).both
    (((test_check (Check.eq ident.right.right (kon 0)).neg).both
      (test_run p (ident.right.left.pair (kon 0)))).either
     ((test_check (Check.eq ident.right.right (kon 1)).neg).both
      (test_run p (ident.right.left.pair (kon 1)))))

theorem no_clash (X : Real M) : ¬Conflict (graph X) := by
  rintro ⟨i,h,t⟩
  have d := (graph_spec _ _).mp h
  rcases t with ⟨a,b⟩|⟨a,b⟩ <;> exact a (d.symm.trans ((graph_pair _ _ _).mp b))

theorem on_graph (X : Real M) (i : N M) : HasAnswer (graph X) i := by
  simp only [HasAnswer,graph_spec,lo_cp,hi_cp]
  unfold bit
  split <;> simp [eq_comm]

theorem total_graph (a : ¬Conflict X) (b : ∀ i, HasAnswer X i) : ∃ Z, X = graph Z := by
  apply (graph_criterion X).mpr
  intro i
  rcases b i with ⟨z,h⟩|⟨z,h⟩
  · have t : ¬bit X (cp (lo i) 1) = 1 := fun e => a ⟨_,e,.inl
      ⟨by rw [hi_cp];exact nz,by rw [lo_cp];exact z⟩⟩
    simp only [t,false_and,not_false_eq_true,true_and,false_or]
    exact ⟨fun e => byContradiction fun y => a ⟨_,e,.inl ⟨y,z⟩⟩,h⟩
  simp only [z,true_and,not_true,false_and,or_false]
  exact ⟨fun e => byContradiction fun y => a ⟨_,e,.inr ⟨y,z⟩⟩,h⟩

theorem local_graph (g : OneGeneric (jump B) G) (h : Fiber p B X G) :
    ∃ k, ∀ H, Agree G H k → OneGeneric B H → ∃ V, Fiber p B V H := by
  obtain ⟨b,d⟩ := conflict_test p
  obtain ⟨W,w⟩ := represents (stream_pc B b).1
  rcases g _ _ (Computes.trans (le_jump B) (stream_pc B b)) w 0 with y|⟨m,t⟩
  · have f : Conflict (run p (graph (join B G))) := (d _ _).mpr ((stream_spec w _ _).mp y)
    rw [show run p (graph (join B G)) = graph X from h] at f
    exact (no_clash X f).elim
  have a : Test (fun i x => HasAnswer (run p x) i) :=
    ((test_run p (ident.left.pair (kon 0))).both
      (Test.unless (Check.eq ident.right (kon 0)) (test_run p ident))).either
    ((test_run p (ident.left.pair (kon 1))).both
      (Test.unless (Check.eq ident.right (kon 1)) (test_run p ident)))
  obtain ⟨q,l⟩ := a
  obtain ⟨k,u⟩ := dense_at_jump g q (fun i => (l _ _).mp (by
    change HasAnswer (run p (graph (join B G))) i
    rw [show run p (graph (join B G)) = graph X from h];exact on_graph _ _))
  refine ⟨plus k m,fun H e y => total_graph ?_ (fun i => (l _ _).mpr (u H (e.mono (leP _ _)) y i))⟩
  exact fun z => t H (e.mono (leQ _ _)) ((stream_spec w _ _).mpr ((d _ _).mp z))

theorem local_typical (g : OneGeneric (jump B) G) (h : Fiber p B X G) (w : N M) :
    ∃ t, InCyl G t ∧ (∀ Y, InCyl Y t → Agree G Y w) ∧
      Typical t (fun Y => ∃ V, Fiber p B V Y) := by
  obtain ⟨k,f⟩ := local_graph g h
  obtain ⟨H,a,b⟩ := LeastPred.Internal.generic_residual B
  exact ⟨Cyl G (plus k w),own _ _,fun _ y => (agreeCyl y).mono (leQ _ _),
    H,a,fun Y u r => f Y ((agreeCyl r).mono (leP _ _)) (b Y u)⟩


end HiddenLC.Internal

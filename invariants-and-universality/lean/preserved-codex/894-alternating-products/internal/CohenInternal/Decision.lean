import CohenInternal.OpenMajority
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Reading Listing.Lottery Listing.Lottery.Shift

open IU823FO.Machine (Smallest)

def Decides (p : Op M) (B R : Real M) (i b : N M) :=
  ∃ z, Smallest (Evidence p B R i) z ∧ lo z = b

theorem first_transfer {B' R' : Real M} (v : Smallest (Evidence p B R i) w)
    (a : Agree B B' w) (b : Agree R R' w) : Smallest (Evidence p B' R' i) w :=
  ⟨v.1.transfer (refl _) a b,fun j y e => v.2 j y
    (e.transfer (.inr y) (fun _ l => (a _ l).symm) (fun _ l => (b _ l).symm))⟩

theorem decision_test (p : Op M) : ∃ q, ∀ B R i,
    Hits q (graph (join B R)) i ↔ Decides p B R (lo i) (hi i) := by
  obtain ⟨f,a⟩ := realize (test_bit (M:=M) ((ident.left.add ident.left).pair ident.right))
  obtain ⟨g,b⟩ := realize (test_bit (M:=M) ((ident.left.add ident.left).succ.pair ident.right))
  have e (B R) : run f (graph (join B R)) = graph B := by
    apply Real.by_mem;intro i
    rw [← bit_one,← bit_one,a,graph_pair,graph_spec,(join_spec _ _ _).1]
  have h (B R) : run g (graph (join B R)) = graph R := by
    apply Real.by_mem;intro i
    rw [← bit_one,← bit_one,b,graph_pair,graph_spec,(join_spec _ _ _).2]
  let F (i v : N M) (x : Real M) :=
    let u := lo (lo v)
    let t := hi (lo v)
    let z := hi v
    lo u = z ∧ lo t = z ∧ Shows (Consumer.queries u) (run f x) ∧
      Shows (Consumer.queries t) (run g x) ∧
      Smallest (Evidence p (sample u) (sample t) (lo i)) z ∧ lo z = hi i
  have l : Test (fun i x => ∃ v, F i v x) := by
    apply Test.ex (F:=F)
    let u := ident (o:=Null M) |>.right.left.left
    let t := ident (o:=Null M) |>.right.left.right
    let z := ident (o:=Null M) |>.right.right
    exact (test_check (Check.eq u.left z)).both ((test_check (Check.eq t.left z)).both
      ((test_dep f (Consumer.queriesPC u)).both ((test_dep g (Consumer.queriesPC t)).both
        ((test_check (firstEvidencePC p u t ident.left.left z)).both
          (test_check (Check.eq z.left ident.left.right))))))
  obtain ⟨q,v⟩ := l
  refine ⟨q,fun B R i => ?_⟩
  simp only [← v,F,e,h,Consumer.queries_spec]
  constructor
  · rintro ⟨d,r,s,u,t,y,m⟩
    refine ⟨_,first_transfer y ?_ ?_,m⟩
    · rw [← r];exact (sample_mem _).same u
    rw [← s];exact (sample_mem _).same t
  rintro ⟨z,l,y⟩
  refine ⟨cp (cp (Cyl B z) (Cyl R z)) z,?_⟩
  simp only [lo_cp,hi_cp]
  exact ⟨lo_tab _ _,lo_tab _ _,own _ _,own _ _,
    first_transfer l (agreeCyl (sample_mem _)) (agreeCyl (sample_mem _)),y⟩

end CohenWords.Internal

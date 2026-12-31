import HiddenLC.Colors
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

variable {d₀ p₀ : Op M}
def HitTarget (A B R : Real M) (d q : Op M) (j : N M) (G : Real M) :=
  ∃ u z, Commits A d j u z ∧ Hits q (graph (join B G))
    (cp (cp (cp j (lo z)) u) (Cyl R (width j u)))

/-- At fixed B and target R, the union of finite hit events is effective
in B joined with R. A is projected out of B, independently of the target. -/
theorem target_open (h : TLe A B) (R : Real M) (d q : Op M) :
    ∃ f W, Computes (bit (join B R)) f ∧ Enumerates f W ∧
      ∀ j G, HitTarget A B R d q j G ↔ OpenAt W j G := by
  obtain ⟨a,t⟩ := prior (h.trans (join_l B R))
  obtain ⟨b,u⟩ := prior (join_l B R)
  obtain ⟨r,y⟩ := prior (join_r B R)
  obtain ⟨g,e⟩ := last_op M
  obtain ⟨x,l⟩ := stitch b g
  have o (G) := l _ B G (u G) (e (join B R) G)
  let F (i z : N M) (X : Real M) :=
    let v := lo z
    let w := lo (hi z)
    let m := hi (hi z)
    AssertFirst d (run a X) i v w ∧
      (Level (width i v) m ∧ Shows (Consumer.queries m) (run r X)) ∧
      bit (run q (run x X)) (cp (cp (cp i (lo w)) v) m) = 1
  have test : Test (fun j X => ∃ z, F j z X) := by
    apply Test.ex (F:=F)
    let v := ident (o:=Null M) |>.right.left
    let w := ident (o:=Null M) |>.right.right.left
    let m := ident (o:=Null M) |>.right.right.right
    exact (assertFirst_test a d ident.left v w).both
      (((test_check (levelPC (ident.left.succ.add v.succ) m)).both
        (test_dep r (Consumer.queriesPC m))).both
          (test_comp q x (((ident.left.pair w.left).pair v).pair m)))
  obtain ⟨f,W,c,i,s⟩ := test_native (join B R) test
  refine ⟨f,W,c,i,fun j G => ?_⟩
  rw [← s]
  simp only [F,t,assertFirst_iff,y,Consumer.queries_spec,level_has,o,run_spec]
  constructor
  · rintro ⟨v,w,m,z⟩
    refine ⟨cp v (cp w (Cyl R (width j v))),?_⟩
    simp only [lo_cp,hi_cp]
    exact ⟨m,trivial,z⟩
  rintro ⟨z,b,g,t⟩
  rw [g] at t
  exact ⟨_,_,b,t⟩

theorem no_target (g : OneGeneric (join B R) G) (h : TLe A B)
    (c : Paints p q) (v : Fiber p B X G)
    (l : OneRow p₀) (u : Selected A d₀ p₀ s)
    (y : ¬OpenAt (atTest s A X) j R) :
    ∃ n, ∀ H, Agree G H n → ¬HitTarget A B R d₀ q j H := by
  obtain ⟨f,W,a,b,t⟩ := target_open h R d₀ q
  rcases g _ _ a b j with m|⟨n,k⟩
  · obtain ⟨w,z,r,i⟩ := (t _ _).mpr m
    have e := (c _ _ v _ _ _ _).mp i
    exact (y (u.hits r ((l.spec _ _ _ _ _ _).mpr e))).elim
  exact ⟨n,fun H e m => k H e ((t _ _).mp m)⟩


end HiddenLC.Internal

import MartinLR.Transfer.TailOracle
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 410000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

theorem issue_tail (ad : AD M) (key : TLe C.K Y) (y : C.o=IU823FO.bit Y)
    (rand : MartinLof Y T) :
    ∃ b, ∀ i, b<i → Thin (issue J O i) i → ¬issue J O i T := by
  have h : Computes C.o (IU823FO.bit C.K) := y.symm ▸ (show Computes (IU823FO.bit Y) _ from key)
  have d := usePC J O y
  have p := issuePC J O y h ident.left ident.right
  rw [y] at d p
  exact Test.summable ad d (issueL J O) p rand

theorem clean (ad : AD M) (H : Catalogue w) (u : TLe (join w X) Y)
    (a : TLe A₀ Y) (y : C.o=IU823FO.bit Y) (key : TLe C.K Y) (rand : MartinLof Y T) :
    ∃ b, ∀ k, b≤k → ∀ c x t, AtCall J k c x t → Cut.Limit C.K (cutOf c) →
      ¬raw J (J.observer H u a y) k c x t T := by
  let O := J.observer H u a y
  obtain ⟨b,g⟩ := issue_tail J O ad key y rand
  refine ⟨b,fun k l c x t v s => ?_⟩
  obtain ⟨j,r⟩ := v.1
  have p := ll (J.increments k) (asVisit J r).low
  have z := g (lo x) (llt l (Sle.mp p))
  rw [issueAt J O v] at z
  exact z (spoil_price J H u a y v s (branchIn J k c x t))

def Selected (D T : Real M) (k c x t j l z : N M) :=
  AtLimit J O (Occupation J (roll J O T)) D T k c x t ∧
  Limit.Good (plan c (lo x)) (actual J O k c x t T) (R J k c (lo x)) (Q J O k)
    (roll J O T (lo x)) D j l z

theorem late_good (ad : AD M) (H : Catalogue w) (u : TLe (join w X) Y)
    (a : TLe A₀ Y) (y : C.o=IU823FO.bit Y) (key : TLe C.K Y) (rand : MartinLof Y T)
    (h : Late J (J.observer H u a y) D T) :
    ∃ b, ∀ k, b≤k → ∃ c x t j l z, Selected J (J.observer H u a y) D T k c x t j l z := by
  let O := J.observer H u a y
  obtain ⟨b,r⟩ := clean J ad H u a y key rand
  obtain ⟨d,q⟩ := late_limits J y H u a h
  refine ⟨b+d,fun k v => ?_⟩
  obtain ⟨c,x,t,p⟩ := q k (ll (leQ _ _) v) _ (occupationD J (rollIn J O y T))
  have e := p.2.2.1
  have g := drawn J (rollBox J O y T) p.1
  have f := branchIn J k c x t
  obtain ⟨j,l,z,w⟩ := good J O p f (branch_ok J p.1 e) (valid_table J H u a y p.1 e f T)
    g.1 g.2 (r k (ll (leP _ _) v) c x t p.1 e)
  exact ⟨c,x,t,j,l,z,p,w⟩

theorem selected_residual {F : Real M → M.obj} {Z : Real M} (ad : AD M)
    (key : TLe K Z) (h : Residual F K Z) :
    ∃ w X A a T D, Z=join w X ∧ F Z=degree A ∧
    Marks.RandomMark Z (Hierarchy.joined K) (join a T) ∧
    degree (join Z a)=degree (jump Z) ∧ MartinLof (join Z a) D ∧ TLe D A ∧
    ∃ e, ∃ H : Catalogue w, ∃ C : Course M, ∃ J : Journal C (join w X) e,
      ∃ y : C.o=IU823FO.bit (join (join w X) a), C.K=K ∧
      ∃ b, ∀ k, b≤k → ∃ c x t j l z,
        Selected J (J.observer H (join_l _ _) (join_r _ _) y) D T k c x t j l z := by
  obtain ⟨w,X,A,a,T,D,rfl,v,m,r,d,q,i,H,C,J,y,k,l⟩ := h
  subst K
  exact ⟨w,X,A,a,T,D,rfl,v,m,r,d,q,i,H,C,J,y,rfl,
    late_good J ad H _ _ y (key.trans (join_l _ _)) (vanLambalgen.mp m.1).2 l⟩

end Visits
end MartinLR.Transfer

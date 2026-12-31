import CohenInternal.Word
import FirstJump.Internal.Shifted.Density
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

def width (j u : N M) := plus (S j) (S u)
def indicates (t v : N M) := look (hi t) v
def OneRow (p : Op M) := ∀ A V j t u w, Mark (atTest p A V) (cp (cp j t) u) w ↔
  Level (width j u) w ∧ indicates t (Cyl V (lo t)) = w

theorem make_row (M : Model.{u}) : ∃ p : Op M, OneRow p := by
  obtain ⟨s,l⟩ := last_op M
  let F (z v : N M) (x : Real M) :=
    let t := hi (lo (lo z))
    (Level (lo t) v ∧ Shows (Consumer.queries v) (run s x)) ∧
      Level (width (lo (lo (lo z))) (hi (lo z))) (hi z) ∧ indicates t v = hi z
  have d : Test (fun z x => ∃ v, F z v x) := by
    apply Test.ex (F:=F)
    let a := ident (o:=Null M) |>.left.left
    let b := a.left.right
    exact ((test_check (levelPC b.left ident.right)).both
      (test_dep s (Consumer.queriesPC ident.right))).both
      ((test_check (levelPC (a.left.left.succ.add a.right.succ) ident.left.right)).both
        (test_check (Check.eq (b.right.look ident.right) ident.left.right)))
  obtain ⟨p,a⟩ := realize d
  refine ⟨p,fun A V j t u w => ?_⟩
  simp only [Mark,atTest,← bit_one,a,F,lo_cp,hi_cp,l,Consumer.queries_spec,level_has]
  exact ⟨fun ⟨_,rfl,b⟩ => b, fun b => ⟨_,rfl,b⟩⟩

theorem OneRow.spec (q : OneRow p) (A V R : Real M) (j t u : N M) :
    OpenAt (atTest p A V) (cp (cp j t) u) R ↔
      indicates t (Cyl V (lo t)) = Cyl R (width j u) := by
  constructor
  · rintro ⟨w,h,b⟩
    obtain ⟨v,g⟩ := (q _ _ _ _ _ _).mp h
    exact g.trans ((level_has _ _ _).mp ⟨v,b⟩)
  exact fun h => ⟨_,(q _ _ _ _ _ _).mpr ⟨⟨_,rfl⟩,h⟩,own _ _⟩

theorem OneRow.paid (q : OneRow p) (A : Real M) : WithinBudget A p := by
  intro V j t u n
  let W := atTest p A V
  let e := cp (cp j t) u
  by_cases b : ∃ w, Hit W e n w
  · obtain ⟨_,_,_,w,_,c,_⟩ := b
    obtain ⟨⟨x,rfl⟩,d⟩ := (q _ _ _ _ _ _).mp c
    obtain ⟨U,b,g⟩ := thin_cyl x (refl (width j u))
    apply clopen_le (stageR W e n) (stageL W e n) b
    intro r h
    exact g r (((q.spec A V r j t u).mp (stage_open _ h)).symm.trans d)
  have y : charge W e n = 0 := (Card.zero (P:=Hit W e n) (fun w t => b ⟨w,t⟩)).value
  change stretch (charge W e n) _ ≤ _
  rw [y,zero_stretch]
  exact zle _

def Covers (q : Op M) (i : N M) (B : Real M) :=
  ∀ w, Level (width (lo (lo i)) (hi i)) w →
    ∃ G, InCyl G (look (hi i) 1) ∧ Hits q (graph (join B G)) (cp i w)

theorem make_cover (q : Op M) :
    ∃ r : Op M, ∀ i B, Hits r (graph B) i ↔ Covers q i B := by
  let m := fun i : N M => width (lo (lo i)) (hi i)
  let F := fun i w X => Level (m i) w → AcceptedC q (cp i w) (look (hi i) 1) X
  have a : Computes (Null M) m := ident.left.left.succ.add ident.right.succ
  have p : Test (fun i X => ∀ w, w < slots (m i) → F i w X) := by
    apply Test.every (F:=F) _ (lastWordPC a).succ
    exact Test.unless (levelPC (a.ap ident.left) ident.right)
      (projectC q (ident.left.pair ident.right) (ident.left.right.look (kon 1)))
  obtain ⟨r,u⟩ := p
  refine ⟨r,fun i B => ?_⟩
  rw [← u]
  simp only [F,acceptedC_iff]
  exact ⟨fun t w h => t _ (slot_bound h) h,fun t w _ => t w⟩

def Paints (p q : Op M) := ∀ B V, run p (graph B) = graph V → ∀ j t u w,
  Hits q (graph B) (cp (cp (cp j t) u) w) ↔ indicates t (Cyl V (lo t)) = w

def FinitePaint (p q : Op M) := ∀ B j t u w,
  Hits q (graph B) (cp (cp (cp j t) u) w) ↔
    ∃ v, (Level (lo t) v ∧ Shows (Consumer.queries v) (run p (graph B))) ∧ indicates t v = w

theorem make_paint (p : Op M) : ∃ q : Op M, FinitePaint p q := by
  let F := fun i v X =>
    let t := hi (lo (lo i))
    (Level (lo t) v ∧ Shows (Consumer.queries v) (run p X)) ∧ indicates t v = hi i
  have a : Test (fun i X => ∃ v, F i v X) := by
    apply Test.ex (F:=F)
    let t := ident (o:=Null M) |>.left.left.left.right
    exact ((test_check (levelPC t.left ident.right)).both
      (test_dep p (Consumer.queriesPC ident.right))).both
      (test_check (Check.eq (t.right.look ident.right) ident.left.right))
  obtain ⟨q,b⟩ := a
  refine ⟨q,fun B j t u w => ?_⟩
  simp only [←b,F,lo_cp,hi_cp]

theorem FinitePaint.total (a : FinitePaint p q) : Paints p q := by
  intro B V h j t u w
  rw [a]
  simp only [h,Consumer.queries_spec,level_has]
  exact ⟨fun ⟨_,rfl,y⟩ => y,fun y => ⟨_,rfl,y⟩⟩


end HiddenLC.Internal

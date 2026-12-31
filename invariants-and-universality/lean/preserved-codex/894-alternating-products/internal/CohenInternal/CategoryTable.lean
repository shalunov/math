import CohenInternal.Realized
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

def Row (t v w : N M) := Level (lo t) w ∧ Mask (look (hi t) v) w
def Affordable (t v j u : N M) :=
  stretch (count (Row t v)) (plus (S j) (S u)) ≤ pow (lo t)

theorem rowPC (g : Computes (Null M) a) (h : Computes (Null M) b) (u : Computes (Null M) c) :
    Check (Null M) (fun i => Row (a i) (b i) (c i)) :=
  (levelPC g.left u).both (Listing.maskPC (g.right.look h) u)

theorem row_countPC (g : Computes (Null M) a) (h : Computes (Null M) b) :
    Computes (Null M) (fun i => count (Row (a i) (b i))) :=
  countLevelPC (T:=fun i => Row (a i) (b i))
    (rowPC (g.ap ident.left) (h.ap ident.left) ident.right) g.left (fun _ _ y => y.1)

theorem affordablePC (t : Computes (Null M) a) (v : Computes (Null M) b)
    (j : Computes (Null M) c) (u : Computes (Null M) d) :
    Check (Null M) (fun i => Affordable (a i) (b i) (c i) (d i)) :=
  Check.le (shiftPC (row_countPC t v) (j.succ.add u.succ)) (shiftPC (kon 1) t.left)

def TableRow (p : Op M) :=
  ∀ A V j t u w, Mark (atTest p A V) (cp (cp j t) u) w ↔
    Affordable t (Cyl V (lo t)) j u ∧ Row t (Cyl V (lo t)) w

theorem level_has (V : Real M) (w i : N M) :
    Level i w ∧ InCyl V w ↔ w = Cyl V i := by
  constructor
  · rintro ⟨⟨X,rfl⟩,a⟩
    exact cyl_eq (agreeCyl a)
  rintro rfl
  exact ⟨⟨V,rfl⟩,own _ _⟩

theorem category_table (M : Model.{u}) : ∃ p : Op M, TableRow p := by
  obtain ⟨s,l⟩ := last_op M
  let F (z v : N M) (x : Real M) :=
    let t := hi (lo (lo z))
    (Level (lo t) v ∧ Shows (Consumer.queries v) (run s x)) ∧
      Affordable t v (lo (lo (lo z))) (hi (lo z)) ∧ Row t v (hi z)
  have d : Test (fun z x => ∃ v, F z v x) := by
    apply Test.ex (F:=F)
    let t := ident (o:=Null M) |>.left.left.left.right
    exact ((test_check (levelPC t.left ident.right)).both
      (test_dep s (Consumer.queriesPC ident.right))).both
      ((test_check (affordablePC t ident.right ident.left.left.left.left ident.left.left.right)).both
        (test_check (rowPC t ident.right ident.left.right)))
  obtain ⟨p,a⟩ := realize d
  refine ⟨p,fun A V j t u w => ?_⟩
  simp only [Mark,atTest,← bit_one,a,F,lo_cp,hi_cp,l,Consumer.queries_spec,level_has]
  exact ⟨fun ⟨_,rfl,b⟩ => b, fun b => ⟨_,rfl,b⟩⟩

theorem TableRow.at_pair (h : TableRow p) (A V S : Real M) (j t u : N M) :
    OpenAt (atTest p A V) (cp (cp j t) u) S ↔
      Affordable t (Cyl V (lo t)) j u ∧ Mask (look (hi t) (Cyl V (lo t))) (Cyl S (lo t)) := by
  constructor
  · rintro ⟨w,v,s⟩
    obtain ⟨b,l,c⟩ := (h _ _ _ _ _ _).mp v
    obtain rfl := (level_has S w _).mp ⟨l,s⟩
    exact ⟨b,c⟩
  rintro ⟨b,s⟩
  exact ⟨_,(h _ _ _ _ _ _).mpr ⟨b,⟨_,rfl⟩,s⟩,own _ _⟩

end CohenWords.Internal

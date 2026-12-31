import CohenInternal.ReverseCost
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

def ReverseTable (p r : Op M) :=
  ∀ A V j t u w, Mark (atTest r A V) (cp (cp j t) u) w ↔
    Cheap p j t u (Cyl (join A V) (lo w)) (lo w) ∧
    ByWord p t (Cyl (join A V) (lo w)) (lo w) w

theorem reverse_table (p : Op M) : ∃ r, ReverseTable p r := by
  let F (z v : N M) (x : Real M) :=
    let t := hi (lo (lo z))
    let w := hi z
    (Level (lo w) v ∧ Shows (Consumer.queries v) x) ∧
      Cheap p (lo (lo (lo z))) t (hi (lo z)) v (lo w) ∧ ByWord p t v (lo w) w
  have d : Test (fun z x => ∃ v, F z v x) := by
    apply Test.ex (F:=F)
    let t := ident (o:=Null M) |>.left.left.left.right
    let w := ident (o:=Null M) |>.left.right
    let a := Consumer.queriesPC (M:=M) ident.right
    have y : Test (fun z x => Shows (Consumer.queries (hi z)) x) :=
      Test.every (F:=fun i j x => bit x (look (Consumer.queries (hi i)) j) = 1)
        (test_bit ((a.ap ident.left).look ident.right)) a.left
    exact ((test_check (levelPC w.left ident.right)).both y).both
      ((test_check (cheapPC p ident.left.left.left.left t ident.left.left.right ident.right w.left)).both
        (test_check (byWordPC p t ident.right w.left w)))
  obtain ⟨r,h⟩ := realize d
  refine ⟨r,fun A V j t u w => ?_⟩
  simp only [Mark,atTest,← bit_one,h,F,lo_cp,hi_cp,Consumer.queries_spec,level_has]
  exact ⟨fun ⟨_,rfl,b⟩ => b,fun b => ⟨_,rfl,b⟩⟩

theorem ByTime.transfer {t : N M} {B' R' : Real M} (v : ByTime p t B R n) (u : n ≤ m)
    (a : Agree B B' n) (b : Agree R R' n) : ByTime p t B' R' m := by
  obtain ⟨w,l,h,y,z⟩ := v
  exact ⟨w,l,h,y,z.transfer u a b⟩

theorem ByTime.monotone {t : N M} (v : ByTime p t B R n) (u : n ≤ m) : ByTime p t B R m :=
  v.transfer u (fun _ _ => rfl) (fun _ _ => rfl)

theorem byTime_iff (p : Op M) (t : N M) (B R : Real M) (h : N M) :
    ByTime p t B R h ↔ ByWord p t (Cyl B h) h (Cyl R h) := by
  have x := agreeCyl (sample_mem (Cyl B h))
  have y := agreeCyl (sample_mem (Cyl R h))
  exact ⟨fun v => ⟨⟨R,rfl⟩,v.transfer (refl _) x y⟩,
    fun v => v.2.transfer (refl _) (fun _ l => (x _ l).symm) (fun _ l => (y _ l).symm)⟩

theorem byTimeR (p : Op M) (t : N M) (B : Real M) (h : N M) :
    Region M (fun R => ByTime p t B R h) := by
  intro Γ C X r
  apply D.congr _ (fun _ => (byTime_iff _ _ _ _ _).symm)
  exact (byWordPC p (kon t) (kon (Cyl B h)) (kon h) ident).localPred (cylD r (Num.const h))

theorem byTimeL (p : Op M) (t : N M) (B : Real M) (h : N M) :
    Local h (fun R => ByTime p t B R h) :=
  fun _ _ g v => v.transfer (refl _) (fun _ _ => rfl) g

theorem byTime_size (p : Op M) (t : N M) (B : Real M) (h : N M) :
    size (fun R => ByTime p t B R h) h = count (ByWord p t (Cyl B h) h) := by
  apply congrArg count
  apply funext;intro w;apply propext
  constructor
  · rintro ⟨R,rfl,v⟩
    exact (byTime_iff _ _ _ _ _).mp v
  intro g
  have l := g.1
  obtain ⟨R,rfl⟩ := l
  exact ⟨_,rfl,(byTime_iff _ _ _ _ _).mpr g⟩

theorem ReverseTable.at_pair {r : Op M} (h : ReverseTable p r) (A V R : Real M) (j t u : N M) :
    OpenAt (atTest r A V) (cp (cp j t) u) R ↔
      ∃ k, Cheap p j t u (Cyl (join A V) k) k ∧ ByTime p t (join A V) R k := by
  constructor
  · rintro ⟨w,b,y⟩
    obtain ⟨l,g⟩ := (h _ _ _ _ _ _).mp b
    have v := (level_has R w _).mp ⟨g.1,y⟩
    exact ⟨lo w,l,(byTime_iff _ _ _ _ _).mpr (by rw [← v];exact g)⟩
  rintro ⟨k,b,g⟩
  refine ⟨_,(h _ _ _ _ _ _).mpr ?_,own R k⟩
  rw [show lo (Cyl R k) = k from lo_tab _ _]
  exact ⟨b,(byTime_iff _ _ _ _ _).mp g⟩

end CohenWords.Internal

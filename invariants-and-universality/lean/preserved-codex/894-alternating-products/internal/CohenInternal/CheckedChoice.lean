import CohenInternal.Search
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

/-- A negative answer can be witnessed by a different value on a total graph. -/
def Refute (X : Real M) (u : N M) :=
  ∃ y, y ≠ hi u ∧ bit X (cp (lo u) y) = 1

theorem refute_test (p : Op M) (f : Computes (Null M) a) :
    Test (fun i x => Refute (run p x) (a i)) :=
  Test.ex (F:=fun i y x => y ≠ hi (a i) ∧ bit (run p x) (cp (lo (a i)) y) = 1)
    ((test_check (Check.eq ident.right (f.ap ident.left).right).neg).both
      (test_run p ((f.ap ident.left).left.pair ident.right)))

theorem refute_iff (B : Real M) (u : N M) : Refute (graph B) u ↔ ¬bit (graph B) u = 1 := by
  simp only [Refute,graph_spec,lo_cp,hi_cp]
  exact ⟨fun ⟨_,d,v⟩ g => d (v.symm.trans g),fun d => ⟨_,d,rfl⟩⟩

def Fails (d : Op M) (X : Real M) (q t : N M) :=
  ¬ d.live (cp q t) ∨
    ∃ j, j < lo (d.need (cp q t)) ∧ Refute X (look (d.need (cp q t)) j)

theorem fails_test (p d : Op M) (f : Computes (Null M) a) (g : Computes (Null M) b) :
    Test (fun i x => Fails d (run p x) (a i) (b i)) := by
  let t := d.asks.ap (f.pair g)
  apply Test.either (test_check (d.test.pre (f.pair g)).neg)
  apply Test.ex (F:=fun i j x => j < lo (d.need (cp (a i) (b i))) ∧
    Refute (run p x) (look (d.need (cp (a i) (b i))) j))
  exact (test_check (Check.lt ident.right (t.ap ident.left).left)).both
    (refute_test p ((t.ap ident.left).look ident.right))

theorem fails_iff (d : Op M) (B : Real M) (q t : N M) :
    Fails d (graph B) q t ↔ ¬ Fires d (graph B) q t := by
  simp only [Fails,Fires,Shows,refute_iff]
  constructor
  · rintro (b|⟨j,v,w⟩) h
    · exact b h.1
    exact w (h.2 j v)
  intro k
  by_cases b : d.live (cp q t)
  · obtain ⟨j,t⟩ := not_forall.mp (fun h => k ⟨b,h⟩)
    exact .inr ⟨j,Classical.not_imp.mp t⟩
  exact .inl b

def AssertFirst (d : Op M) (X : Real M) (j u z : N M) :=
  Fires d X (cp (cp j (lo z)) u) (hi z) ∧
    ∀ t, t < z → Fails d X (cp (cp j (lo t)) u) (hi t)

theorem assertFirst_iff (d : Op M) (B : Real M) (j u z : N M) :
    AssertFirst d (graph B) j u z ↔ Commits B d j u z := by
  simp only [AssertFirst,Commits,IU823FO.Machine.Smallest,OffersTable,fails_iff]

theorem assertFirst_test (p d : Op M) (f : Computes (Null M) a) (g : Computes (Null M) b)
    (h : Computes (Null M) c) : Test (fun i x => AssertFirst d (run p x) (a i) (b i) (c i)) := by
  let k := ((f.pair h.left).pair g).pair h.right
  apply Test.both ((test_check (d.test.pre k)).both (test_dep p (d.asks.ap k)))
  apply Test.every (F:=fun i t x => Fails d (run p x) (cp (cp (a i) (lo t)) (b i)) (hi t)) _ h
  exact fails_test p d (((f.ap ident.left).pair ident.right.left).pair (g.ap ident.left))
    ident.right.right

end CohenWords.Internal

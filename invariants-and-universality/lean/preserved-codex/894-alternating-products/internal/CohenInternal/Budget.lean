import CohenInternal.CheckedChoice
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

def WithinBudget (A : Real M) (p : Op M) :=
  ∀ V j t u n, stretch (charge (atTest p A V) (cp (cp j t) u) n) (plus (S j) (S u)) ≤ pow n

def Selected (A : Real M) (d p r : Op M) :=
  ∀ V j w, Mark (atTest r A V) j w ↔
    ∃ u z, Commits A d j u z ∧ Mark (atTest p A V) (cp (cp j (lo z)) u) w

theorem select_program (A : Real M) (d p : Op M) : ∃ r, Selected A d p r := by
  obtain ⟨a,v⟩ := prior (TLe.refl A)
  let P := fun i z x => AssertFirst d (run a x) (lo i) (lo z) (hi z) ∧
    bit (run p x) (cp (cp (cp (lo i) (lo (hi z))) (lo z)) (hi i)) = 1
  have t : Test (fun i x => ∃ z, P i z x) := by
    apply Test.ex (F:=P)
    exact (assertFirst_test a d ident.left.left ident.right.left ident.right.right).both
      (test_run p (((ident.left.left.pair ident.right.right.left).pair ident.right.left).pair
        ident.left.right))
  obtain ⟨r,g⟩ := realize t
  refine ⟨r,fun V j w => ?_⟩
  simp only [atTest,Mark,← bit_one,g,P,lo_cp,hi_cp,v,assertFirst_iff]
  constructor
  · rintro ⟨z,a,b⟩
    exact ⟨_,_,a,b⟩
  rintro ⟨u,z,a,b⟩
  exact ⟨cp u z,by simpa only [lo_cp,hi_cp] using And.intro a b⟩

theorem Selected.budget {r : Op M} (h : Selected A s p r) (b : WithinBudget A p) : Paid A r := by
  intro V j n
  let F (u w : N M) := ∃ z, Commits A s j u z ∧ Hit (atTest p A V) (cp (cp j (lo z)) u) n w
  have f : SeqDef M F := by
    intro Γ C I J i w
    apply D.exN
    let z := Num.norm (IU823FO.V.last C)
    have t := (commitsPC A s (kon j) ident.left ident.right).localPred (i.up.cp z)
    simp only [lo_cp,hi_cp] at t
    exact t.and (hitD (RV.const _) (((Num.const _).cp z.lo).cp i.up) (Num.const _) w.up)
  have l (u w) (v : F u w) : Level n w := by
    obtain ⟨_,_,y⟩ := v
    exact hit_level y
  apply geom_cover (hit_count _ _ _) (hit_pred _ _ _) f l
  · intro u
    have c := finite_level (P:=F u) (fun w => f (Num.const u) w) (l u)
    by_cases a : ∃ z, Commits A s j u z
    · obtain ⟨z,y⟩ := a
      refine ll (stretch_mono _ (c.subset (hit_count _ _ _) ?_)) (b V j (lo z) u n)
      rintro w ⟨v,g,t⟩
      rwa [y.unique g]
    rw [(Card.zero (P:=F u) (fun _ v => a ⟨_,v.choose_spec.1⟩)).value,zero_stretch]
    exact zle _
  rintro _ ⟨X,rfl,w,l,m,t⟩
  obtain ⟨u,z,a,c⟩ := (h V j w).mp m
  exact ⟨u,z,a,X,rfl,w,l,c,t⟩

theorem Selected.hits {r : Op M} (h : Selected A s p r) (v : Commits A s i j k)
    (w : OpenAt (atTest p A X) (cp (cp i (lo k)) j) Y) :
    OpenAt (atTest r A X) i Y := by
  obtain ⟨u,a,b⟩ := w
  exact ⟨_,(h X i _).mpr ⟨_,_,v,a⟩,b⟩

end CohenWords.Internal
